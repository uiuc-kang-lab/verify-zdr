# A stopped issuer bound for the packet application

The application theorem now computes the cost of transferring from each active issuer experiment to its packet reference. Four finite populations take part. On each side the active population contains that source's own issuer word, visible acquisition and retained configuration. The reference population is constructed from the original application sampler, using the same weighted setup and fresh fair suffix tape as the packet bound. All four runs use the same public stopping and decision functions. [Trial construction and correspondence](lift.rs) · [Application theorem](application_bound.rs)

## Ticket units

Let A and B be the two positive active source weights. Both reference populations have weight W, the original setup weight times two to the number of suffix bits. Write x and y for the two active acceptance counts, and dL and dR for their respective **within-arm** stopped discrepancy numerators. The units of dL and dR are AW and BW. In either guessing orientation, the baseline is ABW out of 2ABW, and the largest permitted excess is

```text
B × dL + AB × (left.limit + packet epsilon + right.limit) + A × dR
```

The same excess bounds W times the absolute value of xB − yA. Unequal active weights, duplicate tickets, early stopping, zero-weight rows and zero suffix horizon use the same formula. An active population of total zero has no normalized probability and falls outside this theorem. Each inner limit is the original joint public-header and addressed-private-callback budget. The common packet choice persists across all rounds.

Either arm may independently choose one of three methods for its transfer cost.

- `Exact` uses the sharp stopped issuer ledger. It charges reached claims and conditional responses, subtracts the disclosure lost at the issuer cutoff, charges additional public setup and actually observed continuation, and subtracts a phase boundary hidden by the final observation.
- `BeforeSuffix` bounds the preceding quantity using only the public setup checkpoint and the protected configuration retained on still-open rows. Later replies need not be tabulated. A separate payment for a suffix discrepancy on the same pair of populations would double count this comparison.
- `Branching` uses the two actual source/reference public word laws. It applies #429’s normalized reservation theorem when their conditional next-event cross-products agree on every reached active prefix, including exhaustion. Both differing tails after a stop and unequal original totals are allowed. That arm then pays zero. A pair of equal issuer logs alone supplies none of these rate equalities.

Prospective deployment estimates use the pre-suffix method or justified conditional rates. The exact method may require a complete suffix law. [Stopped issuer ledger](../stopped-issuer-handoff/README.md) · [Branching reservations](../branching-prefix-reservation/README.md)

## Correspondence at the acquisition boundary

The reference annotator accepts a function from the reached setup to a normalized issuer word and a public acquisition prelude. It chooses both **before** enumerating the fresh fair suffix coins. The common public handoff decision is a function only of that prelude. For each positive ticket the same originally sampled application trial must be recovered on an open handoff, preserving its state, environment, host, test and exact sequence of per-round draws. Its reconstructed world must equal the original source-side world of that packet plan. On a closed handoff no packet history enters the observer.

On every positive reference ticket, the preselected decision function must be the public stopped observer on **every** candidate joint history. The function receives the public portion through the original `host_stream` and can also see the declared public acquisition. This requirement can be checked at observer construction time. It rules out a trial-specific test chosen to agree only on the realized vote. The common environment and host functions determine later choices from the histories visible to them. In this theorem the observer seed is fixed. A common legitimately sampled public seed can be handled by conditioning, with its actual weights and the same strategy in each fibre.

For the typed sequential acquisition, `issuer_acquisition_labels::from_reached` recovers the public handoff gate from the End item and last public attempt. It handles empty acquisitions, terminal results and Ready prefixes ending at Limit or Policy. Coupled with #433’s original `acquire` postcondition it pairs the exact returned retained object, including earlier queue and sealed challenger state, with the new trial. Connecting that object to a particular world's initial state and certified scheduler remains a source correspondence obligation. [Typed adapter](acquisition.rs)

## Packet specialization and deployment scope

`issuer_packet_application::complete` calls the original two-arm joint theorem with its two signed middle inequalities. `issuer_packet_instance::complete` calls the executable packet reduction’s application theorem directly. It computes the single epsilon from the common integer assignment to the original symbolic packet expression. The signed forward and reverse assignment requirements, port caps, legal representation, local/challenger product and the applicable primitive assumptions stay in force. Both issuers’ reference metadata factor through the local input; the sealed challenger is unavailable to these public labelers. [Concrete signed corollary](packet.rs) · [Packet reduction](../ideal-attestation/middle_packet_reduction.md)

The concrete middle driver begins with its selected fresh scheduler. A live deployment that has already consumed packet contexts or used a challenger key needs evidence reconciling those states and the legal single-process transcript, or an appropriate retained-driver instantiation of the general theorem. The selected local input and its initial state, source ticket weights, joint prelude, correlated protected state, public emitters and any timing observations must be justified for each actual arm. This article supplies a finite mathematical bound. AWS authorization, deployment measurements, efficient sampling and numerical primitive assignments need their own evidence.

## Replay

```sh
source scripts/env.sh
TMPDIR=/dev/shm python3 -B proof/issuer-packet-application-bound/check.py --check
```

Use `--sources` for a separate full source checkout. The checker reconstructs both frozen parent stages, compares their overlapping Rust files, and admits only the previously verified proof-body change to the header profile. It checks the actual middle evaluator and packet driver against their frozen stage. The single combined crate is then verified strictly with its addressed and query-driver dependencies. Negative controls alter world binding, observer history, carried state, branching reservations, normalization, the single packet allowance, and the signed certificate.
