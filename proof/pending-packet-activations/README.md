# Traffic inputs awaiting a backend return

An admitted invocation consumes one game input as soon as the actual scheduler enters `HandshakeOracle::first`, `HandshakeOracle::respond` or `TrafficOracle::apply`. Its caller can remain blocked with that input charged and the completed-call list unchanged. A backend that returns `None` or `Out::Silent` completes that same invocation. It adds a returned-silent entry and consumes no additional input. [Entry theorem and transcript](pending.rs) · [Original callback delegates](invoke.rs)

The checker starts from the merged seven-port scheduler. The public quota check supplies an erased permit carrying its exact prior ledger, completed rows, candidate port, seven limits and optional command horizon. It passes through the normal scheduling, stream and lane methods to the original backend call. At that site the driver has admitted the addressed port and the meter has already charged it. The callback receives its original arguments. Each proof-only issued witness establishes its quota before the callback runs. After the actual callback returns, its caller records the observed result class. The original public scheduler methods retain their executable signatures, and the quota wrapper still returns their genuine public operation results. [Composition](assemble.py) · [Predecessor](../packet-schedule-resources/README.md)

## What a finite prefix contains

For a linear history starting with an idle scheduler and consisting of k issue/return events, the issued sequence has ⌈k/2⌉ entries and the completed sequence has ⌊k/2⌋. An odd-length prefix ends with the exact outstanding address. A receipt for a returned-silent operation contains both events. Every issued port count respects the original replication capacities, the predeclared port quota and the optional command horizon. Local setup, refused calls and stream I/O retain the previous traffic counts. The theorem treats a prefix of the operation stream, so an external cutoff can occur while a callback is still blocked. [Prefix theorem](pending.rs)

The scope is one outstanding synchronous backend invocation per scheduler owner. Multiple addressed protocol sessions can interleave between operations. A host observation needs a source-backed way to identify both the actual game-input boundary and its order. Native socket acceptance, a queued write, a missed deadline and silence on the public wire each need their own correspondence to such a boundary. A finite pending observation leaves the possibility of a later return open. The theorem assumes successful ordinary Rust execution up to the selected cut and makes no assertion about completion time.

## Finite authentication costs

A finite common game law may mix completed scheduler rows and stopped prefixes. Every positive-weight stopped row supplies its issued sequence from a qualified entry witness with the common limits, horizon and replication capacities. The proof takes the per-port maximum over the exact issued counts, including outstanding calls, and calls the original directional authentication ticket theorem. Replacing a positive-weight pending case with an invented silent completion would change its event history. The counts alone cannot determine whether an internal game authentication event occurred before the backend stopped returning.

A deployment estimate still needs the same feasible adversary, unconditioned shared-bit game and full execution support, the correspondence of actual inputs to the game including its stopping behavior, a correctly identified whole-run failure event, and justified primitive, time and size bounds. The checked theorem permits a stopped row only within a law for which that original correspondence bound is justified. [Mixed population proof](population.rs) · [Authentication bounds](../packet-authentication-cost/README.md)

## Replay

```sh
source scripts/env.sh
python3 -B proof/pending-packet-activations/replay.py > /tmp/pending-packet.json
cmp /tmp/pending-packet.json proof/pending-packet-activations/evidence.json
```

A sparse checkout can use `--source-root` with a full checkout of the pinned parents. The verifier runs one worker. The Rust test builds both the original and joined scheduler and exercises each real backend method under a blocking gate. It holds every reached call, observes the entered address, releases the gate, and checks the genuine returned class and the counters that the scheduler supplies on return. Another case ends the fixture process while its second first-flight invocation is still blocked. It has two issued inputs and one completed return. The two builds must agree on every tested address, return class and count. The fixture is ordinary Rust with a deterministic backend. [Blocking test](blocking.rs) · [Replay and semantic controls](replay.py)
