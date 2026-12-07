# How many fresh issuer returns must explain client approval?

A public observer can ask the trusted client to approve an offer for its own challenge and observe the success bit before supplying a private request. This article covers a setup that combines a finite collection of issuer records fixed before that draw with subsequent calls to a restricted issuer. It derives a necessary number of ideal outcomes in which a measured, authenticated issuer return after the draw accounts for that approval. [Original approval test](../ideal-attestation/setup.rs) · [Issuer and signing-origin model](../ideal-attestation/issuer_offer_origin.rs)

## What counts as a return

The executable monitor freezes the prior collection, receives the challenge, and records the issuer activity at the cut. It can issue any finite number of requests on the selected restricted issuer with that challenge. For each call, the existing `form` authorizes the claim and consumes the permit to request a document. The original `scan` checks a returned document using the Nitro verifier. The monitor then calls the old `test_offer` on the offer bytes supplied to the public client. That test invokes production `client::approve`. The log, candidate signer family and returned notes are verification data. The observer sees one bit. [Executable monitor](book.rs) · [Original restricted issuer](../ideal-attestation/public_context_bootstrap.rs)

For each credited ticket, the proof exhibits one return from the interval between the draw and the approval test. The issuer authorized its claim and returned the document in its offer. The independent auditor authenticated that document. The public client's accepted signing leaf and exact COSE signing input equal those from the same return. Its challenge, responder key, four deployment fields and measurement match the client's verified approval. The measurement is checked against the PCR-derived digest in the provisioned signed payload. When both providers implement the same hash function, the authorized claim’s binding also equals the exact report data in the client’s signed claims. This identifies the signed statement even if the outer COSE encoding or signature bytes differ. The interval dates the authenticated document return. The first creation time of that signature is a separate fact, particularly when an issuer can return cached evidence. Each trial contributes once regardless of how many times the issuer was called. [Signing-row witness](coverage.rs)

Denials, missing or malformed documents, absent audit notes and outcomes that never reach approval generate no credited binding. The draw value and its distribution are external inputs to the monitor. The finite population must represent the declared public test schedule, including its failures. For a schedule that can stop before an approval attempt, such a stop contributes zero approvals if the experiment makes the bit available as a refusal. For other stopping observables a separate game/test correspondence is required. An unrelated measured return cannot pay for an approval with a different signing input or non-owning epoch.

## Ticket bound

Let the real trial population have positive integer weight `R` and approval weight `a`. Let the ideal population have positive integer weight `I`. Each ideal outcome belongs to its actual prior-history group. Within group `h`, its archive of `m_h` issuance records is fixed before the challenge, and the maximum weight of any particular challenge is at most `c_h`. The conditional point-probability bound is therefore `c_h / I_h` for groups of positive weight. Archived challenges may repeat. Reaching an archive can be correlated with all earlier public events.

The ideal acceptance mass separates into three disjoint counts. `H` counts approved outcomes whose challenge hits the prior archive. `E` counts approvals outside such hits where the production monitor records a leaf-coverage, provisioning, signing-origin or unequal-input binding-hash exception. The union counts once per ticket. `F` counts the remaining approvals actually bound to an authenticated online return. The selected signing row establishes the binding even if an existing responder key was reused. The cap `C = Σ_h min(I_h, m_h c_h)` bounds `H`. For a conditionally uniform 32-byte challenge the per-history factor is at most `min(1, m_h / 2^256)`. Marginal uniformity alone cannot supply the conditional premise. [History concentration proof](../ideal-attestation/histories.rs)

For allowed difference `ε` between the real and ideal approval rates, the proof establishes

```text
F ≥ max(0, ceil(I × (a/R − ε) − H − E))
F ≥ max(0, ceil(I × (a/R − ε) − C − E))
```

The exact rational cutoff is strictly positive whenever the expression inside the ceiling is positive. Every smaller integer fails the one-sided approval-rate requirement even with the specified archive and exception allowances. The threshold concerns that inequality alone. Other tests, availability and the joint application law have further requirements. A separately justified lower target `p ≤ a/R` may replace `a/R`. Here ε measures the difference of event probabilities. An equal-prior observer's excess probability of guessing the arm has half that scale. [Verified partition and integer threshold](mass.rs)

For a hypothetical real approval rate of 4/5 and ε of 1/10, a 17-ticket ideal population needs at least 12 approval tickets. Two historical tickets and one off-archive exceptional ticket leave a minimum of nine credited online tickets. If the two historical tickets and the exceptional ticket also have matching online returns, they retain their original charges. In the worked population two failed calls and three unrelated returns contribute zero. For a hypothetical target of 2/5, ε of 1/3, a six-ticket population and one historical ticket, the minimum is zero. The examples assign hypothetical integer weights. No measured production rate enters them. [Exact calculator and examples](examples.py)

## Replaying the result

Run these commands from a complete checkout with the repository’s pinned offline toolchain.

```sh
source scripts/env.sh
python proof/fresh-issuer-coverage/check.py > /tmp/fresh-issuer-coverage.json
cmp /tmp/fresh-issuer-coverage.json proof/fresh-issuer-coverage/evidence.json
```

The checker rebuilds and verifies the full production boundary crate, stages the original production approval article and restricted issuer/auditor definitions, and runs two complete single-threaded article checks. Each mutation must fail at the named proof obligation. The exact calculator also compares its result against exhaustive rational search on 22,680 small inputs. Temporary build output follows `TMPDIR`. [Checker](check.py) · [Portable receipt](evidence.json)

Applying the bound requires an actual law for the two populations and the challenge timing/distribution, trustworthy audit records for the same issuer handle and client, provisioning and coverage of the signer family, and the client's preexisting root, time, signature, hash and Noise contracts. The mixed model makes availability of an online measured issuer an explicit setup grant. The v1 experiment and its ideal capabilities retain their published semantics. The proof supplies neither such a grant nor a rate of successful Nitro issuance, a fresh attestation or a full simulation argument.
