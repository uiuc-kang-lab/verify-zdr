# Public approvals across three finite populations

A resource-bounded environment tests its own client before sending any application request. Its bit is true when more than T distinct public challenges have received ordinary client approval. The same executable observer handles both arms. On each completed test it appends the actual original Trial to an erased history and returns exactly the threshold bit for that history. Missing, blocked or incomplete client calls add no decision. The wrapper uses the original policy, challenge and offer inputs and the #497 report extractor. A strengthened erased postcondition records equality of the actual probe's nonce set and the history's approved nonce set. The verifier checks the original function body again. [Executable bridge](watch.rs) · [Production reduction](../approval-statement-reuse/README.md) · [v1 experiment](../../assurance/security-experiment.md)

## Real acceptance information

Fix the public threshold T = Nleaf × Nissue + S and an attempt limit C with T < C. If one real trajectory has K approved calls, D repeated successful challenges and X distinct successful challenges, the source observer gives X = K − D. A failed attempt or a challenge's first successful appearance adds no repetition charge. Each completed history has X ≤ C. Writing H for its threshold bit gives the sharp integer inequality X ≤ T + (C−T) H. This also holds at arbitrary bounded partial stops.

If independently justified real-law inputs put the mean of K at least f + r and the mean of D at most r, the real pass probability is at least `max(0,(f−T)/(C−T))`. This uses the actual completed calls and allows arbitrary dependence between their outcomes, scheduling and challenge values. A historical approval or an asserted acceptance rate on one attempt alone supplies no such population bounds. [Real count and tail proofs](comparison.rs)

## Matching an ideal source history to a separately weighted signing game

The candidate population consists of complete finite stopped histories of the same source tester, optionally with its captured chronological monitor prefix. The separate whole-game population contains full verification, signing and comparison call histories and their primitive decisions. If an actual captured prefix matches the beginning of a game row, the checker extends each reached Verify or Compare ordinal into that full row. The earlier-table test at a submitted Verify remains the original chronological one. Later signings and equality of the two *verdict bits alone* earn no credit. On well-indexed game executions the preceding signing-slot theorem limits accepted distinct challenges to T, except on a cryptographic loss or too many uncovered challenges or a reached hash discrepancy. [Slot article](../approval-statement-reuse/RESOURCES.md) · [Prefix and position bridge](watch.rs)

The two populations can have unrelated row orders, cardinalities and positive weight totals I and G. An optional nonnegative integer matrix places units of 1/(I G) between candidate and game rows. For a candidate row of weight w its allocated row sum is at most wG. For a whole-game row of weight v its entire allocated column is at most vI. Partial association therefore permits unmapped or censored rows and splitting among compatible executions without spending a game loss ticket twice.

For passing candidate rows, U counts unallocated mass plus allocated mass with any of these discrepancies, in common units divided by I G.

- Missing capture, a capture inconsistent with that client history, or a mismatched chronological game prefix.
- A leaf or signing attribution outside the declared replication budget, including a report-tagged signing without its actual ordinal and key.
- More than S distinct successful nonces outside enrolled/reached verification agreement, or disagreement for one of the actual compared binding hashes.

A cell with several discrepancies is charged once. An unmatched rejecting or pre-decision stopped row contributes zero. A gate may use a conservative association, including the empty matrix. Each matching passing cell outside this union requires the preceding whole-run signing-game loss. The proof transposes the matrix and bounds each loss column by its *whole-game* weight. This yields `Pideal(pass) ≤ U + Pgame(loss)` without conditioning on matching or requiring all ideal rows be realized. Establishing that a chosen association provides small U still requires external evidence relating actual histories, slots, keys and implementations. [Finite capacity proof](allocation.rs) · [Source application](comparison.rs)

## Distinguishing floor and issuer capability

For one valid whole-game CryptoVerif upper bound p, the absolute difference between the two public pass probabilities is at least

```text
max(0, (f−T)/(C−T) − U − p).
```

The checked inequality preserves the real, candidate and whole-game denominators separately, applies p once, and gives a strict positive criterion. The source extracts at most one original binding comparison over its lifetime and one original signed-message Verify per completed approval. Other users of the same enrolled keys, message sizes, independent keys, concrete signature and hash-family bounds, the complete loss marginal and all time/query costs remain among the reduction premises. A deployment use must show that all three laws represent the fixed policy, rightful observer, relevant hardware and budgeted candidate under comparison. The matrix is an analytical witness and introduces no side observations or calls into either arm. [Exact inherited loss game](../binding-monitor/monitor.cv)

V1 asks the simulator to produce exact public offer bytes and permits publication of public attestation metadata. Its Start/Connect interface does not endow the simulator with a signing key or a post-challenge operation returning a genuine accepted Nitro report for the newly generated responder, policy and binding. The theorem gives a lower bound *if* a candidate lacks enough such coverage and the real observer's approval floor and exception bounds are established. It supplies no signing oracle, does not change the ideal functionality, and establishes no measured deployment rate or universal impossibility claim.

## Exact hypothetical check

The real example has total weight five and three attempts per row. Three tickets approve three different nonces. Two tickets approve the same nonce twice and then stop without a successful third approval. The weighted approved-call count is 13, the repeat count is 2, and the mean distinct count is 11/5. At T=1, the derived real pass floor is 3/5. In a separately weighted candidate population two out of six tickets pass. In the whole game two out of ten tickets lose. Of the 60 possible common units, four passing units remain unallocated, two have an unmatched trace, and two simultaneously have hardware and slot discrepancies. U=8/60=2/15. The resulting advantage floor (3/5−2/15−1/5=4/15) equals the example's actual threshold gap. These are hypothetical arithmetic inputs. The checker also directly expands 1,336 small allocations and rejects individual row and column overspends. [Exact calculation](examples.py)

## Replay

```sh
source scripts/env.sh
python3 -B proof/approval-game-marginals/check.py --check
```

Use `--root` for a separate full checkout containing the pinned sources and tools, and `TMPDIR` for scratch storage. The single-worker replay compiles the joined production boundary with `--no-cheating`, checks each semantic mutation at its intended theorem, and verifies the archived source and experiment hashes. [Checker](check.py)
