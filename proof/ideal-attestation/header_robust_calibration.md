# Header prediction with an imperfect reference histogram

A responder can commit to a suffix using a public reference histogram whose distribution differs from the actual eligible transfers in its public group. The proof calculates the **actual** law directly from the eligible ordinary writers in the reached group. Its **reference** histogram supplies the offer and can have a different total weight. A caller can certify a distance from the actual law, or provide its eligible total and lower counts for any subset of its public chunks. The second route needs no tabulation of all the actual labels. A distance measured between two samples alone establishes a comparison of those samples. [Joined proof](header_robust_calibration.rs) · [Group and ordinary-event premises](header_public_groups.md)

Write **A** and **R** for the total actual and reference ticket weights. For each acknowledged byte string **c**, let **a(c)** and **r(c)** be its combined weights. The verifier uses the larger of the two directional sums

```text
sum over distinct c of max(0, R × a(c) − A × r(c))
sum over distinct c of max(0, A × r(c) − R × a(c))
```

Any upper bound **E** on that quantity works. For positive totals, **E / (A × R)** bounds the difference in probability of every public byte-string predicate. In particular, if **s** reference tickets match the committed suffix and **h** actual tickets match it, then **|R × h − A × s| ≤ E**. This holds simultaneously for all suffixes, with zero hits for waiting. Duplicate and zero-weight rows are allowed. [Finite public-law theorem](../../tee/boundary/src/receipt_public_law.rs) · [Uniform and audited action theorems](header_robust_calibration.rs)

The partial-coverage route multiplies each certified lower count by the reference total. For each distinct known chunk it takes the smaller of this quantity and the reference count times the actual eligible total, then sums to obtain **C**. The theorem constructs **E = A × R − C**. Its premises require the claimed actual total and lower weights to agree with the reached writers. The proof also shows how partially checked writer rows yield sound lower counts by clipping each claim at that row's ticket weight. [Partial coverage](header_overlap.rs) · [Application bridge](header_robust_calibration.rs)

For a positive reference total the upper bound on actual header misses is

```text
min(A, floor((A × (R − s) + E) / R))
```

With an empty or zero-weight reference the cap is **A**. A group with no eligible actual tickets incurs zero header misses. Each covered key adds its actual residual public differences, including differing feedback on matching bytes. Its private charge is exactly the mass of differing addressed replies on equal-public blocks. The recurrence keeps the original first differences on all other keys. It multiplies the prior-round mass by the number of fresh blocks, preserving unused randomness on stopped or already differing executions. The resulting sum bounds the original causal arm's coupling loss and leaves its full-experiment denominator unchanged. [Arm recurrence](header_robust_calibration.rs)

The finite example runs ordinary response writers on an actual group of 16 tickets and commits once using a nine-ticket reference. Their directional excesses are both 26. The reference chooses a suffix that scores five of nine reference tickets and six of 16 actual tickets. The tight allowance gives ten header misses, exactly as observed. Lower counts covering 12 of the 16 source tickets certify 108 common tickets out of 144 after rescaling. The resulting allowance of 36 gives a cap of eleven. Three residual public differences and two public differences on another key give a full public cap of 16 for 15 observed. Five schedules had private first differences and eight stopped among 28 weighted schedules. The fixture checks all 231 legal suffixes, waiting, unequal totals with identical proportions, and the zero-weight reference. [Executable fixture](header_robust_calibration_vectors.rs) · [Replay evidence](header_robust_calibration_evidence.json)

Replay from the repository root with the pinned toolchain.

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_header_robust_calibration.py > /tmp/header-robust-calibration.json
cmp /tmp/header-robust-calibration.json proof/ideal-attestation/header_robust_calibration_evidence.json
```
