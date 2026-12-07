# One origin bound for an adaptive session population

The prior client receipt theorem charges a wrong native record or receipt to a missing matching responder send. This result bounds the probability that **any** eligible visit in an adaptive run is wrong. CryptoVerif’s global injective receipt-origin query is charged once, regardless of the number of polls or revisits. The bound retains a source event-association term and a finite source-to-game distribution term. [Native client result](APPLICATION-RECEIPT.md) · [Finite reduction](adaptive_receipt_origin.rs) · [Replicated Noise game](../noise-packets/README.md)

For nonzero source and game population weights, the ordinary probability statement is

```text
Pr[any wrong eligible source visit]
    ≤ Pr[any eligible visit has a missing or ambiguous event association]
      + TV(source event patterns, encoded game event patterns)
      + B_CV(receipt origin).
```

The source and game tables may have different weights, supports and row counts. In the Verus statement, `cv_bad` bounds the number of bad units of game weight. To apply the symbolic CryptoVerif loss, the finite game table must describe its execution law and the digest/frame interpretation must agree. Taking the actual bad game mass gives the probability form above without rounding a symbolic bound. The proof uses the positive excess mass of their normalized event-pattern marginals. These are internal monitoring patterns, which need not be visible to a network observer. The comparison retains event order and kind, which earlier sends exactly match each receipt’s full field tuple, and whether its observed frame has the prescribed digest. Fresh draws with different secret keys and raw ciphertexts can have exactly the same pattern. A Verus proof establishes that equality for an arbitrary single matched send and receipt. Another shows why two distinct receipt events cannot reuse the one earlier send. [Pattern and finite expectation](adaptive_receipt_origin.rs) · [Excess-mass calculation](../../tee/boundary/src/receipt_public_law.rs)

## From a game occurrence to a client opening

The selected CryptoVerif query compares thirteen fields in their actual order. They identify the responder static key and prologue, the initiator public value and first handshake payload and ciphertext, the responder public value and second handshake payload and ciphertext, the two transport keys, the counter, the transport ciphertext and its plaintext. The receipt must also equal the frame of the digest of that ciphertext. The checker verifies the query’s argument order, the actual client and responder event occurrences, and the receipt output computation in the generated model. It replays the exact query and retains its symbolic loss and dependent time expressions. The proof shows that a valid injective matching on the abstract fields gives a matching after any deterministic serialization, even when serialization merges distinct values. The frame and digest interpretation must agree with the selected algorithms. [Replay](check_adaptive_receipt_origin.py) · [Game instrumentation](../noise-packets/prepare_packets.py)

For each supplied successful client visit reached by its actual source scheduler, the source log must place a responder send before the client’s receipt and interpret the two records against their own endpoints. The selected one-use service has empty handshake payloads and response counter zero. The association identifies the send from the static key and prologue, two handshake packets, counter and ciphertext. If another earlier send has the same selector, or either endpoint’s recorded fields disagree with its own native values, that run is charged one association failure. Plaintext equality between the two endpoints follows from the full game correspondence and the unambiguous send. It then identifies the exact native record, original request ID, ciphertext digest and accepted socket-write prefix. A run containing several bad visits is charged once. [Source association and aggregate theorem](adaptive_receipt_origin.rs)

The statistical result concerns the eligible visits supplied for each run. Applying it to every eligible production receipt requires complete monitoring and correspondence between that monitoring and the mapped model calls. The symbolic CryptoVerif receipt loss applies to its admissible, bounded, multi-context process and attacker. A deployment must bound its source event-association frequency and its event-pattern marginal discrepancy, and instantiate the primitive probabilities and resources. This is an integrity term in application assurance. The public observer’s confidentiality bound still has its phase/write-cut, public test and bit-secrecy terms. [Adaptive privacy test](../noise-packets/RECEIPT-HYBRID.md)

The strict replay verified 521 inference, 682 boundary and 35 producer obligations, including 13 proof functions in this reduction. Five source mutations each produced a failed assertion or postcondition. CryptoVerif proved all four packet queries. Changing the receipt to hash the empty string caused the receipt and bit-secrecy queries to fail while the two transport correspondence queries still passed. The record includes the complete receipt loss, all 31 time definitions it references and the two service image identities inherited from the native application theorem. [Qualification record](adaptive-receipt-origin-evidence.json)

```sh
python3 proof/model-decoder/check_adaptive_receipt_origin.py --phase packet --controls
python3 proof/model-decoder/check_adaptive_receipt_origin.py --phase source --verus /path/to/verus --controls
```
