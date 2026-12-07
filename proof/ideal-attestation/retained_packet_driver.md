# Resuming the actual packet scheduler after public setup

`retained_packet_driver::resume` starts a suffix observer on the live query driver, queue and sealed packet port handed over by the completed prefix. Prior context enrollment, feedback, spent lanes, the challenger's inner state and remaining private words all carry through the handoff. The fair-bit wrapper initializes the suffix observer from its own setup. The strengthened `drive` entry also accepts an existing observer at an arbitrary prior history. The machine receives selected actions and replies. [Verified entry point](retained_packet_driver.rs)

The proof strengthens the existing `packet_reduction::drive` contract and adds ghost reasoning around its original dispatch and recursive return. The checker removes every inserted clause and proof statement and compares the result with the pinned original file. The enlarged scheduler module gives the existing `Snapshot::next` proof a higher solver resource allowance. The executable driver calls the same `Machine::command`, `packet_environment::dispatch` and `Machine::receive`. Each submitted wire retains its original call, destination and typed payload. The final sealed port contains exactly the old wire log followed by those submitted wires, the modeled final challenger state, and the original word stack with one word removed per forward. A forwarded call with a silent answer consumes one word and its channel slot. A refusal, enrollment or feedback command consumes no challenger word.

The supplied queue must already agree with the port's previous calls, and the retained snapshot must account for that queue. The proof preserves both relationships. Its resulting source-level command sequence replays from the actual cut snapshot to the actual final snapshot. Given a replay of the prefix commands to that cut, appending these suffix commands gives one ordered replay from the initial driver. The full queue obeys lane uniqueness, replication slot bounds and per-channel caps from the retained driver's configuration. The runtime reserves one secret word per possible suffix round. Its local builder receives each fair-bit prefix for the corresponding round and precomputes the local word tape. That work counts toward the reduction's cost even when the observer stops early. [Original scheduler](../noise-packets/query_driver.rs) · [Packet reduction](middle_packet_reduction.md)

For a freshly opened context, the original scheduler semantics prove that replaying Start, Context or Prologue is refused. The next ResponderFlight can use that same context. Enrolling an attempt permits InitiatorFirst on its corresponding session. The slot theorem also handles a subsequent context of arbitrary index on a driver whose Start has already completed. [Slot proofs](retained_packet_driver_slots.rs)

## Observer law and scope

The start row is `(local setup, retained snapshot, protected challenger seed)`. For any finite joint law of such rows, `law` identifies the weighted pointwise resumed decisions with the original joint observer's acceptance on the resumed sampler. The retained snapshot can be correlated with the public history and the protected seed. For setup weight `S`, horizon `n` and fair bits per round `b`, the resulting law has weight `S × 2^(nb)`. Empty setup, zero bits and zero rounds are supported.

The earlier unconditioned application theorem initializes its suffix scheduler at an empty snapshot. Applying that application bound to a deployed prefix that consumed packet lanes requires specializing it to this resumed sampler and identifying the actual joint handoff distribution under the selected challenger. Device provenance, feasible challenger enrollment, ordinary wire semantics, the signed computational bounds and complete runtime/resource estimates remain deployment premises. [Unconditioned application bound](unconditioned_packet_application.md)

## Finite runtime replay

An ordinary test port and a finite observer execute the actual scheduler through Start, Context, Prologue, and the existing lanes for both roles. The toy port toggles its hidden state at each invocation and records the private word used by that invocation. Independent checks compare the exact public queue, payloads, addresses, retained state parity and remaining words. The observer uses a private first reply to select output or abandon feedback. Across 15,344 executions, 3,808 silent responder receives consumed their words, 3,712 sends used the pending responder lane, and 768 initiator flights used the newly created attempt. The replay covers an abandoned setup, a silent responder receive followed by an allowed send, refused repeats, early stopping, an enrolled initiator and both guessing orientations. The fixture checks scheduler behavior with a toy challenger. It provides no measured packet-security rate. [Verified fixture](retained_packet_driver_fixture.rs) · [Executable replay](retained_packet_driver_replay.rs)

Run from the repository root with the pinned verifier.

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_retained_packet_driver.py --verus "$ZDR_VERUS"
```
