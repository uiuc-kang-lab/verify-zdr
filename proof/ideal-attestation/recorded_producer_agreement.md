# Private records from ordinary model callback observations

The checked product calls the registered client's selected delivery capability and the ideal client's pending-wire completion. On a qualified real return and an actual private ideal return, it compares the two producers' observed cancellation booleans. With the same recipient, true request including its eight-byte ID, buffer dimensions, output capacity and selected checkpoint digest, equal traces imply one of the following outcomes.

* The two private records are byte-for-byte equal, including status, and the actual real record length is ten plus the response-body length retained by the ideal client.
* The two loaders consumed distinct byte strings which hash to the selected digest.

Both executions use the generic production `Producer<F: FnMut() -> bool>`. At the four existing poll sites the source checker substitutes a function that calls the original closure once, appends its returned boolean to an erased sequence, and returns that same boolean. The source and ideal adapters capture their sequences after their respective handler invocations. The real ledger witness carries the matching invocation, request body, output and completion. The ideal owner retains the invocation's sequence in its private pending claim. Neither operation sends the sequences to the wire or the public scheduler.

A true return terminates generation with cancellation immediately. For all-false returns, the generator loop establishes equality with the deterministic model decision evaluated on a finite, sufficiently long all-false reference. Its length follows from the checked production poll bound. The sequence occurs only in specifications and loop invariants. Execution always obtains its next boolean from its own mutable callback. The text and producer proofs cover validation before polling, formatting, encoding, model generation, decoding and capacity checks, including rejection after the last poll. They derive the exact completion, including the byte count on success.

The theorem conditions on agreement of the two actual observed traces. Coupling the real and ideal cancellation environments is a separate obligation. The ordinary callback type supplies a boolean on each return. The scheduled interface separately distinguishes an unavailable decision from an explicit true cancellation. A missing decision has no corresponding ordinary closure return without a concrete adapter whose behavior specifies one. Execution termination, the existing native floating-point contract, the transport and loader assumptions, deployment selection and authenticity of a release retain their inherited scope.

Run from the repository root with the pinned verifier and packed Qwen checkpoint.

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_recorded_producer_agreement.py --weights /path/to/weights.bf16
```

The checker verifies the combined inference, boundary, scheduler, joint environment and producer crates. It also links the erased comparison product and runs fresh ordinary producer instances with different scratch contents. The execute-time tests record the callback decisions independently and compare the actual encoded records for success, rejection and cancellation.
