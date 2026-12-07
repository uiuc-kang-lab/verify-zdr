# Adaptive challenge exposure at client approval

The issuer-origin ledger identifies the first accepted application tuple that differs from its reached, authorized offer. One possible explanation is an earlier publication that owns the accepted tuple under the current challenge. The new theorem bounds the share of that bucket attributable to a trusted client drawing a challenge that was already present before the draw. It keeps ordinary public callers and publications added after disclosure in the accounting.

## From sampler to approval

The production client calls `ClientStart::new`, resolves an RNG, fills a 32-byte array and consumes that start object to obtain the exact challenge argument passed to the Nitro connection. The pinned static Linux client has SHA-256 `4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38`. Its existing reader proof covers the successful direct and file-backed return sequences, including short reads and interrupted calls. This checker imports the original finite reader article and reproves its obligations. It verifies the existing native evidence fingerprints. [Native evidence](../client-entropy/evidence.json) · [Sampling evidence](../client-entropy/sampling-evidence.json)

A cursor reserves one ordinal and captures the current source issuer ledger before a read starts. A successful native return yields a single-use handle whose challenge is the first 32 supplied bytes. An incomplete return cannot satisfy the general constructor’s precondition. The caller may delay consuming a completed handle. The consumer passes that handle’s challenge to the actual issuer-origin `check` and records its exact optional approval with the reservation. Failed client approvals contribute zero possible prior-owner observations. Denied or abandoned attempts may consume ordinals. A raw call to the public bootstrap may present any bytes.

The finite law fixes public and auxiliary randomness for a policy, then enumerates all ordered tapes of `q` fair challenge candidates. At index `i`, the optional prior publication snapshot is a function of the prefix strictly before candidate `i`. The function may include adaptively selected public challenges, repeated offers, earlier trusted challenges, and initial public records. A stopped policy may return no snapshot. A finite policy can return no snapshot after its horizon, with an empty list of outside challenges there. The complete execution and its eventual first differing acceptance may depend on the entire tape. A source-linked claim must match the pre-draw snapshot, extend it in the actual approval ledger, preserve observed draw ordering and match the native return relation to the same candidate. The experiment uses the weight of all tapes, including failures, refusals and stops. Selecting successful calls alone would change the denominator.

## Bound

For every first differing approval in the original earlier-challenge bucket, the theorem identifies exactly one category.

| Category | Required evidence |
| --- | --- |
| Ordinary caller | The visit uses the public API without a trusted-client draw handle. |
| Unlinked | The handle, its ordering, prefix snapshot, native return, or recorded candidate fails to match the sampled history. |
| After the draw | The sampler link holds. A concrete prior owning issuance for these exact challenge bytes appears in the approval ledger after the sampled snapshot. |
| Pre-draw exposure | The sampler link holds and the sampled candidate equals a challenge already in the pre-draw snapshot. |

The exact exposure numerator counts the complete fair tapes on which a pre-draw hit occurs. At a reached prefix, a matching candidate contributes all remaining continuations once. Unmatched candidates continue recursively. Duplicate authorized offers or reissuances for one challenge consume one candidate at that prefix. The exact numerator upper-bounds the pre-draw share of first differing approvals. A hit can still lead to a refusal or an approved original tuple.

Let `M = 2^256`. If at each reached prefix the pre-draw challenges are covered by prior trusted candidates and at most `v` additional distinct public values, the probability contributed by the pre-draw bucket is at most

```text
min(1, (q·v + q(q−1)/2) / M).
```

The bound follows from the actual distinct exposure count on each prefix. The caller may list duplicate exposures, paying the length of that covering list. The general theorem also accepts a different bound at each depth. The full first-differing-approval numerator retains the other five issuer-origin buckets and the three residual categories above. An additional theorem sums the exact numerators, residuals and resource bounds for integer-weighted contexts fixed before their future fair tapes.

## Scope and replay

The OS byte law conditional on the selected pre-draw state remains an assumption. So do attribution of the actual native draws, complete public-prefix registration for the selected policy, and correspondence between the generated tapes and the deployed visits. The read theorem establishes the byte transfer on success. It supplies no physical entropy estimate. Current operator release bytes must be compared with the pinned client before applying its native evidence. An outside party that learns a challenge before obtaining another authorized offer can create a later publication with that value without guessing. This case retains its full residual mass.

Run `python3 proof/ideal-attestation/check_client_challenge_exposure.py` after loading the pinned Verus toolchain. The offline fixture compiles the original `ClientStart` constructor and consuming projection with a deterministic resolver, exercises unavailable and failed reads, and routes successful challenges into the original locally signed P-384/COSE approval fixture. One draw is held across public publications. An independent four-symbol enumeration tests stopping, repeated publications, a preannounced caller challenge, post-disclosure issuance, and selection on successful responses.
