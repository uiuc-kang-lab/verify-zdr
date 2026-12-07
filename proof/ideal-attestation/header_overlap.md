# Bounding calibration error with partially checked header counts

An operator can bound the effect of incomplete knowledge of the accepted header bytes in a fixed public context. The proof needs the total eligible weight in that context and certified lower counts for any subset of the byte strings. The historical reference distribution may use different units. The result applies to every test on the bytes, including a test chosen using the reference table. [Finite proof](header_overlap.rs)

Let the actual total be **A** and the reference total be **R**. For each string **x**, let **K(x)** be the weight of actual tickets already established for that string and **B(x)** its reference weight. Both totals must be positive to express probabilities. Compute

```text
common = sum over distinct x of min(K(x) × R, B(x) × A)
total variation ≤ (A × R − common) / (A × R)
```

For any event, the absolute difference of its actual and reference probabilities is at most this fraction. The proof establishes both directions of the repository’s finite public-law bound. Using the complete actual table as the covered table gives the exact total variation. Duplicate rows contribute their combined weight to a single string. Unknown or zero-weight strings need no entries in the lower table. [Public-law definitions](../../tee/boundary/src/receipt_public_law.rs)

The checked projection also constructs valid lower counts from a weighted source law. It projects each selected ticket onto its public byte string and caps the contribution from each source row at that row’s original weight. Applying this construction to a deployment requires an execution law for the relevant public context, its eligible total, and evidence identifying the covered tickets in that law. Frequencies from sampled runs alone establish counts only for the sample.

In the repository’s replay, the honest and model-answer schedules each have one ticket on each service. The original service supplies the reference. With just the honest schedule accounted for on the framed service, the bound is **2/4**. Accounting for both reduces it to **0/4**, for the first accepted chunk as well as the complete header. A fixed prediction still misses one of the two complete headers. Equal distributions and perfect prediction answer different questions. These totals describe the two named replay schedules. [Archived header replay](committed_header_writes.md) · [Coverage receipt](header_overlap_evidence.json)

The replay also compares the calculation with the maximum probability gap over all events in 5,590 small finite cases, including unequal totals and partial coverage. Run it from the repository root with the pinned tools.

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_header_overlap.py > /tmp/header-overlap.json
cmp /tmp/header-overlap.json proof/ideal-attestation/header_overlap_evidence.json
```
