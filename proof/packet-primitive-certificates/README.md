# Pricing the nine integrity reductions in the signed packet bound

The checker takes a workload, wrapper operation prices and per-primitive upper bounds. It recomputes the original signed expression and substitutes the five blind and four encryption-exposed integrity reductions. With incomplete evidence it returns an exact inequality for the missing terms. With complete evidence it also runs the original application frontier, including its finite ticket rounding. The subject is the policy with the existing public size guard. Returning a tightened result for the original policy requires an additional first-refusal bound in each arm.

For the existing two-epoch, three-attempt, 64-command metered example, the computed subtotal with no computational prices is

```text
354 / 2^251 + 6 / 2^256 + 24 / 2^128 + 156336 / 2^106.
```

At a hypothetical strict packet goal of 2⁻⁸⁰, the remaining budget is about 8.25253623 × 10⁻²⁵. The nine ChaCha leaves have total signed coefficient 30. The other computational terms have coefficient sum 84. Charging all nine ChaCha advantages still leaves those 84 units to price. The nine replacement terms account for the original AEAD integrity family once. They use five independent block-zero projection bounds and four full-block bounds, each on its own single-key game and time domain.

## What the certificate checks

* `subject_sha256` identifies the external description of the specific feasible caller, common terminal test, both populations, guard and reduction realization. The workload provides complete supported resource bounds in both signed orientations. The same time unit applies to all cost estimates. Subject and evidence hashes identify the external claims to audit. Authenticity, measurement quality and the claimed rates remain the supplier's obligations.
* The original signed source supplies each ordinary primitive call, coefficient, time alias, message lengths, fixed query counts and sampler arguments. The signed call and its exact leaf index form part of the claim domain. Every finite ceiling must cover the required size or count. When an original message-size ceiling is unknown, the certificate can expressly assert coverage for `all_byte_lengths`. A finite time claim needs a finite derived time.
* Each blind leaf uses a 96-bit nonce query returning the first 32 bytes of ChaCha20 block zero. Each exposed leaf uses a single uniformly keyed 64-byte block oracle for both authentication and the payload. The queries are on (nonce, counter). The work checker supplies that leaf's maximum query count. Its inherited signed time plus the applicable wrapper price determines its required time. A missing price or inherited time keeps the numerical claim unresolved. The input binds each supporting evidence digest to the leaf domain and both signed orientations. Universal validity throughout the stated resource ceilings remains an external cryptographic premise.
* At a certified integrity leaf the checker uses the smaller of one and the sum of its ideal and computational upper bounds. For an unresolved leaf its ideal term enters the intercept and its computational term stays missing. The resulting guarded gap is bounded by the intercept plus the weighted sum of those missing advantages, clipped at one. A negative target residual means the supplied upper estimates cannot demonstrate the requested target. The intercept alone does not bound an incomplete experiment. A coefficient-zero leaf does not affect the numerical sum. The original frontier indicates separately whether every position has a concrete assignment.
* For each arm, the optional original-policy input supplies an upper weight for the first eligible refusal, a positive total weight and a supporting evidence digest for that same arm and subject. The checker adds the two fractions once after evaluating the guarded packet gap. Missing either fraction prevents a tightened original-policy result. Transferring an application bound still requires the corresponding caller, vote and middle-game realizations, prefix/arm losses, populations and source assumptions from the application theorem. In particular the caller's original time bound must account for the guarded program and the chosen cost model.

The small Verus article imports the original 45-term generating recipe and proves a coordinate-wise substitution bound for its actual 38-position reported expression, after normalization to one positive denominator. It permits arbitrary remaining per-leaf advantages, clipping, repeated appearances of a leaf and a single first-refusal charge per arm. Three theorem mutations must produce explicit postcondition failures. The application frontier handles the final guessing conversion. [Original signed frontier](../packet-resource-frontier/README.md) · [Blind work](../packet-blind-work/README.md) · [Exposed work](../packet-exposed-tester-work/README.md) · [Public size guard](../packet-uniform-size-guard/README.md)

## Running the checker

From the repository root, the following commands verify the receipt and generate a complete **hypothetical** input set for inspection. The example directory receives four JSON files. In a sparse checkout pass `--sources` with the path to the full source tree.

```sh
python -B proof/packet-primitive-certificates/check.py --verus "$ZDR_VERUS"
python -B proof/packet-primitive-certificates/examples.py /tmp/packet-price-example
python -B proof/packet-primitive-certificates/pricing.py inspect /tmp/packet-price-example/scenario.json --fees /tmp/packet-price-example/rates.json
python -B proof/packet-primitive-certificates/pricing.py evaluate /tmp/packet-price-example/scenario.json --fees /tmp/packet-price-example/rates.json --certificate /tmp/packet-price-example/certificate.json
```

For a new subject, start with a JSON object containing `subject_sha256`, `time_unit` and `workload` in the existing frontier format. The `fees` command emits the two scoped predecessor price templates. Populate all operation rates and their evidence basis in each priced mode, or use JSON null for a whole unpriced mode. Then run `certificate` with the intended fees to obtain the scoped leaf slots, and `inspect` to see each required resource coordinate. Every filled `claim` needs its evidence digest, the slot's `domain_sha256`, `orientations` set to `both_signed_orientations`, an exact rational `upper`, and an ordered list of `through` entries with the indicated `argument` and certified `maximum`. Exact integers and rational strings are accepted. The optional `--target` is a strict target for the packet gap.

The supplied scenario uses hypothetical different positive advantages at the 35 unresolved positions and illustrative costs in abstract units. With all 38 positions filled the guarded integer allowance is zero at weight 1,048,576. If original first-refusal bounds are 1/8 and 3/48, the original allowance becomes 196,608 and the conditional guessing bound becomes 19/32. These rates and probabilities demonstrate the calculation. Qualified deployment measurements and real primitive advantage estimates remain open.
