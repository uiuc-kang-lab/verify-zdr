# One-pass public stopping observer

The online observer maintains a running number of matching public transfers. After the empty-prefix test it visits each arriving token once, adds the current match if present, and compares the updated number with the requested occurrence. It records a token’s terminal flag independently of that comparison. A matching terminal token can therefore set both flags. An empty input without an immediate rule stop leaves both flags clear.

`Monitor::new` compiles the selection and final vote polarity. Callers check `done` before requesting another token. `observe` borrows one typed transfer while the monitor is open. `finish` consumes the monitor and returns the prefix length, both stop flags, chosen boolean vote and operation counters. Only the proof stores a history. Executable state consists of the fixed-size selector, numeric counters and flags. No prefix buffer or retained payload is needed.

`lifted` applies that interface to a typed public slice. Verus proves that the returned length identifies the exact original `Matches` prefix, both stop flags match, and the returned bit matches the chosen vote polarity. On lengths supported by the original rescanning implementation, `compare` executes both adapters, proves equality of those outputs, and proves that each counted class has at most the previous count.

## Exact operation counts

For a cut after `n` observed tokens, the seven classes have the following counts.

| Class | Count |
| --- | --- |
| Compile the selector, orientation and initial bookkeeping | 1 |
| Test the occurrence threshold | n + 1 |
| Construct a prefix view | 0 |
| Visit a public token | n |
| Inspect a payload byte | One for each observed nonempty payload when the first-byte probe is enabled, otherwise zero |
| Process an arrival and its terminal flag | n |
| Compute and return the final vote | 1 |

The selector evaluates its first-byte probe before the metadata conjunction, as the original `Matches` implementation does. A nonempty transfer with the wrong kind or destination still incurs one byte inspection when the probe is enabled. An empty payload incurs none. The check on the empty prefix is present for both immediate stops and exhausted inputs.

The uniform token ceiling must fit the target’s `usize` and leave room for the initial threshold check in the `u64` counter. On a 64-bit target this permits up to 18,446,744,073,709,551,614 observed tokens in the representability model. The bound does not imply an allocation of that size is feasible. The online form also handles an input delivered one token at a time. For a common budget that permits a payload probe, the byte cap is `n` even on individual runs with the probe disabled.

`runtime` passes the linear counts and uniform ceilings to the existing signed packet interval arithmetic. Its common-unit prices must cover this implementation’s operation classes. An application must account for the remaining Adversary & Environment cost, including production or decoding of transfers, surrounding host logic and any work that uses the result. Neither the event counts nor the archived timings certify a deployment-wide time limit.

## Evidence

The native vectors drive the live online monitor and the existing `Watch`. They also execute the formally related rescanning and one-pass slice adapters. The checker compares the outputs with the original Python public-archive reader and the previously frozen per-class counts for 15 selections on three honest archived schedules. Additional vectors cover both stop flags on one token, repeated matches, an empty payload within a metadata mismatch, empty input and malformed data after a stop. The fixture requests another input record only while the online monitor is open.

```bash
source scripts/env.sh
python3 proof/ideal-attestation/incremental_stop_check.py --verus "$ZDR_VERUS"
```
