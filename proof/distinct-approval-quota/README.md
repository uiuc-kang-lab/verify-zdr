# A public test of an issuer’s shared document budget

An environment runs the ordinary approval check for its own bounded series of client attempts and stops before submitting application data. It stores each distinct public challenge for which its verifier returned success. At any finite cutoff it can test whether that count exceeds a public threshold. The observer passes the public policy, nonce and offered bytes to the original `setup::test_offer`, which calls `client::approve`. The approval result includes the client’s ordinary initiator setup. A repeat of a successful challenge leaves the count unchanged. Only completed local tests enter the prefix. The proof connects the actual Rust observer state to the set from all earlier calls, including the empty prefix. [Executable observer](observer.rs) · [Original tester](../ideal-attestation/setup.rs) · [Experiment v1](../../assurance/security-experiment.md)

## A limit shared across attempts

`gate::Limited<I>` owns one issuer and implements its original `Issuer` interface. It forwards authorization to the inner issuer. A public limit covers all subsequent document calls, or only calls for one named provisioned context. Each covered call consumes a ticket before invoking the inner issuer, including a call that returns no document. After exhaustion it returns `None` without invoking the inner issuer. Other contexts can still use the underlying issuer in the named-context mode. Every successful document came from an actual delegated call. The wrapper’s erased activity ledger records its own authorize and document results, including the locally refused document calls. [Candidate implementation](gate.rs) · [Issuer interface](../ideal-attestation/public_context_bootstrap.rs)

For a single instance, the verifier proves that the number of distinct in-scope challenges with a usable-size document is at most its initial ticket count, even when calls interleave, permits are acquired earlier, a challenge repeats, or a permitted call is unsuccessful. The count includes any nonempty returned bytes within the service evidence limit. A signature need not verify for these bytes to spend capacity. `gate::certify` gives the same upper bound on a suffix of that instance’s activity. Its run annotations, issuer ledger and the bound itself are proof data. The public test reads only its own nonces and approval decisions. [Ledger cut and capacity](gate.rs)

## Why a passing challenge consumes coverage

For each finished test, the argument locates the returned document at ordinal `return.before.len() + 1` in the original issuer activity. That occurrence follows successful authorization on the same claim. Its signed input, measured binding and challenge match the accepted test under the antecedents of the existing client theorem. The test’s draw and completion cuts must lie inside the proposed shared activity interval. A future document cannot explain an earlier test. The proof handles two choices. [Attribution and containment](quota.rs) · [Fresh signing witness](../fresh-issuer-coverage/coverage.rs)

- Across all contexts, any credited and aligned post-draw return can supply this witness, including a return from a stopped service handshake.
- In a named context, the proof uses #472’s retained-first classification for the same protected run and original cutoff. Only its retained current transport and matching context qualify. Approval through an earlier or stopped return, a missing or incorrectly matched run, or a different slot is covered by the residual if that challenge approved. [Retained witness](../fresh-responder-tickets/tickets.rs)

For one trajectory let `D` be the set of challenges with eligible document events in the selected activity interval. Let `X` be the set of approved challenges on attempts outside the chosen attribution, including archive hits, exceptions and unmatched cuts. `quota::path_cover` proves that the actual observed set is contained in `D ∪ X`. Duplicate approved nonces count once, within and across these sets. For any nonnegative budgets q and s, more than q+s distinct approvals require either more than q distinct document challenges or more than s residual challenges on that same path. For a population of runs recorded from the concrete issuer of capacity q, `gate::capped_gap` eliminates the document-overflow term for every positive-weight trajectory. If none exceeds s residual challenges, the ideal test always returns false.

## Distinguishing probability

Let R and I be the positive total weights of the real and ideal **whole stopped trajectories**. Let A and B be their ticket masses where the public test crosses q+s, and C the ideal mass where either resource exceeds its budget. `quota::public_threshold_gap` proves B ≤ C and the following lower bound for this observer.

```text
|A/R − B/I| ≥ max(0, A·I − C·R) / (R·I)
```

The laws may have different integer denominators, adaptive challenges, correlated outcomes and different finite stopping times. No draw-independence or positive real acceptance estimate is required. The bound can detect dependence invisible to the one-attempt marginals. In a hypothetical two-attempt distribution with distinct public nonces, the real law gives equal weight to 00 and 11 and the ideal law gives equal weight to 01 and 10. Both positions have acceptance rate one half. Testing for two distinct approvals succeeds with probability one half in the real example and zero in the ideal example. The checker uses four and six total tickets respectively. These Boolean patterns illustrate the calculation. [Finite-law theorem](quota.rs) · [Exact calculation](check.py)

To apply the bound to v1, both whole-trajectory laws must belong to the chosen budgeted environment and adversary, with the declared stops, verifier policy and clock, client coins, and actual offered bytes. The threshold must fit a machine word, and its own client must complete each counted check. The set can be maintained using at most 32 bytes per distinct nonce and a linear number of 32-byte comparisons per completed test, in addition to the calls to the verifier. All client and simulation work must fit the v1 budgets. A conclusion using a shared issuer cap requires one such instance or a separately justified joint bound over every accessible issuance path. Independent fresh wrappers can each spend their own quotas. The target experiment grants no online issuer. The result is conditional on the named candidate setup, actual source-law correspondence and bounded residual. No rate of real approval, joint execution on physical hardware, or deployment upper bound on the residual is supplied by the fixtures.

## Replay

From a full checkout containing the pinned offline toolchain, run the single-thread verifier and compiled host fixtures.

```sh
source scripts/env.sh
python3 -B proof/distinct-approval-quota/check.py --check
```

`--root` selects the full source tree for a sparse proof checkout. `TMPDIR` selects scratch storage for compilation. The checker verifies the original boundary crate with the three predecessor articles and new modules, rejects semantic changes at their intended theorem, and compares 16,384 prefixes of synthetic observation inputs against an independent set. Twelve candidate-issuer schedules exercise repeated calls, denied authorization, delegated failure, exhaustion, and other-context calls. The only fixture documents are one-byte invalid markers.
