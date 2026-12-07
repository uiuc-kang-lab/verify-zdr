# Running a receipt program before the next packet arrives

The driver accepts one labeled public Noise release or one poll at a time. It can return a final guess before the release stream ends. The `poll` theorem proves that this guess equals the existing completed-trace tester on **every compatible future release sequence**. The same driver handles every finite public polling program, including cycles, lane revisits, partial records and missing receipts. Its inputs are the public program, the poll budget, released request ciphertext and receipt fields, and explicit close events. [Driver and proof](causal_receipt_driver.rs) · [Completed-trace tester](FINITE-RECEIPT-PROGRAM.md)

## What a poll can decide

A lane keeps the first released request and receipt. Its first advanced poll fixes the accepted-write cut, and subsequent advances resume at the exact consumed cursor. A poll advances when the required number of bytes is available, the cut has been reached, both first releases are known, or this lane has closed. These checks establish that all compatible continuations will deliver the same count and give the same answer to the selected byte test. A pending poll returns `Wait` and leaves the complete driver state unchanged. The caller may publish a release, close a different lane, or stop at that prefix.

Closing a lane makes additional publications to it fail. Closing the stream makes all later publications fail. Calling `finish` closes the stream and completes the remaining public polls within the existing budget. Closing is an action the caller takes by ending or restricting the monitored input. An absence of packets at the current instant does not establish closure. The prefix theorem allows any appended sequence that preserves the first fields of closed lanes, including every subsequent sequence this API accepts.

`undecidable_prefix` shows why some first polls must wait. A program asks whether the first byte is absent. At an empty public prefix, permanently stopping gives the completed-trace answer true. Releasing a request later gives false, for arbitrary request ciphertext, nonce counter and frame. Both futures share the entire initial public view. The compiled fixture runs the same driver through both continuations. [Counterexample and generated interleavings](causal_receipt_vectors.rs)

The whole-prefix simulator delivers every committed byte to generic public Rust scheduling and decision callbacks. Its proof uses one shared full-prefix comparison across all byte computations. [Whole public receipt histories](RECEIPT-PREFIX-SIMULATOR.md)

## Resource and experiment boundary

Let `t` count calls to `poll`, including waits, `m` count accepted releases, `k` count advanced polls and `l` count individually closed lanes. The driver stores at most `m + k + l` records plus its fixed state. It borrows the public input slices for their lifetime and performs no cryptographic calls. Each poll scans at most `m` releases, `k` cursor entries and `l` closed-lane entries. Publishing and closing each scan at most `l` entries. Budgets for retaining the supplied public bytes and the caller’s event and poll counts still apply.

This supplies online scheduling for the public request/receipt tester when the game driver can deliver labeled releases and observe or choose closure. It computes the tested byte from public data. The labels, release times and lane closures used in a deployment must still come from admitted observations or actions. The proof does not generate offers or handshake keys, establish native-to-game event identity, bound the probability of mismatched source fields, or implement the ideal service’s interactions with an arbitrary adversary and its private client environment. [Normative experiment](../../assurance/security-experiment.md) · [Authenticated source events](../model-decoder/FORWARD-REQUEST-ORIGIN.md)

The replay strictly verifies the boundary crate, the two predecessor interpreters and the new driver. It compiles the driver and compares interleaved operations with an independent implementation that materializes the current byte stream. Every resulting final bit is also compared with the original completed-trace tester.

```sh
source scripts/env.sh
python3 proof/noise-packets/check_causal_receipt_driver.py
```

[Verification counts, runtime cases and semantic controls](causal-receipt-driver-evidence.json)
