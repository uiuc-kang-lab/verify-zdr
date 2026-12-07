# Coupling sequential setup to the measured application

The application theorem bounds both acceptance directions when a real sequential draw and the measured application disagree with positive probability. It uses one witness for each challenger arm. The arms may have different packet ports, protected state types, entropy populations and coupling witnesses. They still share the same public setup policy, context limit, format, gate and observer.

The executable `collect` calls the sequential `Draw::draw` once per supplied ticket. It keeps the actual reached driver, queue and sealed port at that handoff. Each record identifies the published attempts, stop reason, public label and the scheduler snapshot and challenger seed used by the suffix. The canonical published attempt includes the public request, outcome, offered evidence, order stream and packet replies. The remaining word stack is part of the seed. The measured comparator reads one public event per completed attempt. Its decoder can use the current event and its preceding history. An application using another framing needs to justify its translation into these events. The public stop reason is decoded from the finished public history.

## Local evidence

At each reached pair of prefixes, the certificate supplies a finite table of next public outcome pairs. Each edge allocates integer counts from both parent populations. Every original row is accounted for across its children, and both columns give the same mass to the edge. For a row of mass `w` in its own next-symbol group of mass `d`, its child allocation `a` on an edge of mass `m` satisfies `a × d = w × m`. Other groups contribute zero. This condition preserves the distribution of every underlying row within a group, even after observing the other side’s next symbol. Splitting a collection by its future secret to fit the other side’s next public move breaks the condition. The draw and measured law must have equal original total weight, as required by the signed game’s common ticket denominator. The certificate can refine both sets of counts by a common positive factor to represent fractional splits exactly.

The first different public attempt, stop reason, public label or gate charges its edge’s mass once. Equal terminal decisions proceed to a matrix coupling the remaining actual ticket rows on each side. The approximate theorem charges the terminal mass with unequal public labels or unequal open scheduler/challenger residuals. A closed vote uses the common public label, so its protected state may differ. The exact-law specialization also compares closed residuals. Zero-weight branches require no transition or terminal matrix. The combined charges never exceed the initial refined population.

## Application guarantee

Let `q` be the number of fair suffix tapes. If an arm’s public and residual masses are `P` and `R` after refining counts by `s > 0`, any nonnegative integer budget `B` with `(P + R) × q ≤ s × B` bounds its original vote difference in either orientation. Zero loss with the strict endpoint comparison establishes the existing `Side::aligned` equality for every finite-law test.

The complete theorem applies the generated CryptoVerif arithmetic to the two actual draw votes using both signed orientations and the finite sequential query envelope. It adds the two setup budgets once each to the resulting middle-game allowance, then applies the measured application transfer with its stopped mass, bootstrap difference and per-round public/private allowances. A zero matched setup mass needs neither transport witness nor signed packet premise.

The application still needs the finite populations, their observation framing and terminal decoder, the measured device transition law, in-arm risk evidence and the signed packet assumptions. A production interpretation also needs an applicable authorized issuer, challenger/primitive interpretation, deployment and observer correspondence. The numerical examples use toy data.

## Finite examples

In the four-ticket example, one side reaches an open handoff twice and a terminal refusal twice. The other reaches the same open handoff three times and the same refusal once. One ticket first differs on its public outcome. Of the two matched open tickets, one has a different retained key. The application allowance therefore pays for two of four setup tickets. The matched refusal also has a different protected key, so the strict full-law comparison pays for three of four.

A second four-ticket example needs a fractional split inside a three-ticket public group. Tripling both populations gives twelve integer units, with three units of public first difference and four units of residual disagreement. Dividing by the common refinement recovers one original public ticket and four-thirds of an original residual ticket.

## Replay

From the repository root, select the pinned toolchain and run the checker.

```bash
source scripts/env.sh
python3 proof/ideal-attestation/check_setup_population.py --verus "$ZDR_VERUS"
```

The checker pins the finite-query application and its staged sources, rebuilds the strict dependencies and combined article, rejects targeted semantic mutations, executes the recorded-draw fixture and evaluates finite transport vectors with exact rational arithmetic.
