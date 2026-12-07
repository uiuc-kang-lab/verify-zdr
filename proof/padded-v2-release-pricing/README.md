# Exact prices for the native V2 worker and branch bound

The checker computes an exact rational application bound from qualified inputs
for the selected native x86 padded profile. It preserves the original packet
roster, worker cap precision, weighted branch roots, and absolute acceptance
gap. The output reports which worker caps follow from the supplied primitive
assumptions or reached-mass certificates. All results are conditional on
those inputs satisfying the underlying theorems. [Original roster bridge](../padded-packet-roster-bridge/README.md)

## Worker ceilings

Let `K = 2^256`, let `F` be the application fair tape volume, and let `m` be
the focused worker's mass. The denominator of `two::fee` is `F K^10 m`.
The first transitions carry a `K^4 m` population and multiply by the
continuation scale `F K^6`. The public-salt split adds a common reference
population factor to both sides, which cancels. Each second-flight continuation
has mass `F K^7`. Its later split and traffic terms carry their original
`F K^4` normalization and the `K^3` multiplicity. Summing over the first
flight's uniform sealing word and the original caller and exponent weights,
then restoring `K^2` unused first-target words, gives `F K^10 m` again.
Thus a uniform upper on each normalized conditional gap gives one upper for
its original weighted term. [First extract fee](../padded-public-salt-extract/extract.rs) · [First-flight weighted continuation](../padded-odh-traffic/odh_traffic.rs) · [Second flight](../padded-handshake-traffic/continuation.rs) · [Split and traffic](../padded-split-traffic/comparison.rs) · [Original fee](../padded-two-starts/two.rs)

There are two first DH decisions, two fixed-public-salt extraction tests, two
first HMAC expansion tests, two second-mix extraction tests, two second-mix
expansion tests, two final-split extraction tests, two final-split expansion
tests, two request block tests, and two response block tests. The checker uses
one ceiling per role, each covering both copies and both orientations, and
adds twice the sum of the nine ceilings. A ceiling must hold for the exact
challenge law and every corresponding complete tester on the admitted
support. The first HMAC extraction uses the fixed protocol-name key. It has
its own slot. Record an exact absolute acceptance gap, with any needed
guessing-advantage conversion already applied. [Public-salt assumptions](../padded-public-salt-extract/README.md)

Both full-block traffic roles require a ceiling through 962 challenger
accesses. The worker proof permits any valid operand in either direction
through 61,454 plaintext bytes, including continuations after any first-frame
reply from the challenge. Each role uses its own challenge key and one seal
with empty associated data and nonce zero. It accesses counter zero for
authentication and at most 961 payload counters. The stock request fixture
exercises 258 blocks for its own width. The pricing scope uses the larger
bound for every admitted tester. [Operand validity](../padded-selected-send/selected.rs) · [Adaptive operands](../padded-duplex-privacy/duplex.rs) · [Block feed](../packet-traffic-privacy/traffic.rs) · [Stock workload](../padded-packet-work/README.md)

For each worker the checker takes the smaller of this primitive price and
a qualified upper on the fraction of its mass that reaches a bit-sensitive
send. A reach ceiling must cover every positive-weight stratum of that
worker in the original telescoping hybrid. An omitted reach ceiling
uses one. An incomplete primitive assignment can still use a reach ceiling.
For a fresh roster with original driver fuel at most one, the existing
theorem supplies zero caps directly.
Multiply the selected bound by the original precision `d` and round up
to obtain the integer cap `C_i`. The packet numerator is bounded by
`R × sum(C_i)` for original positive roster mass `R`. This gives the
conservative envelope `sum(C_i) / d` for the middle gap. Priced strata
retain the original tester legality, provider, and entropy premises.
[Reach and cap theorem](../padded-sensitive-worker-cost/README.md)

## Branch counts

For one arm with ticket width `N`, depth `k`, original root weights `w_j`
and certified reserves `r_j`, the checker uses `N^k × sum(w_j)` as the
total and `sum(w_j × r_j)` as the retained mass. These inputs come from
the branch certificate and its two original marginals. It adds each arm's
lost fraction to the packet envelope, clips at one, and reports whether the
conditional result fits the requested gap. The modeled ballot rates must
match the exact scored packet roster with the same original stopped driver.
[Branch theorem](../padded-branch-reply-envelope/README.md) · [Signed composition](../padded-host-envelope-composition/README.md)

## Inputs and replay

Use the following fields in `request.json`.

| Field | Contents |
| --- | --- |
| `format` | `fv-zdr/padded-native-v2-worker-pricing/v1` |
| `subject` | `workload_sha256`, `roster_sha256`, `tester_domain_sha256` identifying the qualified workload, exact roster and tester domains |
| `limits` | `time_unit`, integer `complete_tester_time` and `fuel`, plus `evidence_sha256` |
| `precision`, `roster_mass` | Positive integers from the packet theorem |
| `workers` | Entries in original roster order, each null or an object with `reach_upper` and `evidence_sha256` |
| `primitives` | Role objects with `upper`, `scope_sha256`, `evidence_sha256`, `through_time`, and `through_accesses` |
| `outer` | `real` and `ideal`, each with `width`, `depth`, `roots`, and `evidence_sha256`. Each root is an object with integer `weight` and `reserve`. |
| `partial_packet` | Optional `real` and/or `ideal` entries with integer `uncovered_weight`, `evidence_sha256`, and optional integer `total_weight`. |
| `target` | Exact upper bound sought for the absolute application gap |

For each partial packet claim the denominator is the sum of the original
root weights for that arm. A supplied `total_weight` must equal that sum.
The sum must be a positive multiple of the original packet `roster_mass`,
so it represents a whole number of copies of the full packet roster.
The uncovered weight must lie between zero and the original total.
The calculator adds the exact uncovered fraction once per declared arm,
alongside the two exterior losses and the original packet fee. The report
labels a revised request's omitted arm `assumed_exact_correspondence`.
It shows both per-arm charges,
the pinned partial correspondence proof sources and the target headroom
after exterior and partial losses. Primitive domains remain identical for
the same tester inputs. [Partial packet realization](../padded-partial-packet-realization/README.md) · [Signed composition with packet-rate gaps](../padded-bounded-packet-rate-gap/README.md)

Probability fields accept integers or exact rational strings such as
`"1/1024"`. Start with an empty `primitives` object and run `inspect` to
obtain the nine exact scope digests and query limits. The tester domain
identifies the chosen clamped DH and reference-point distribution, the
first salt, legal application operands, the authorized host semantics, and
the admitted conditional continuations. Supply a complete tester time in
one unit, including setup, other workers, host and environment work, wrappers,
sampling, and the final test. The separate local-seal count covers only the
other-worker transport work identified by the existing meter.
[Normative budgets](../../assurance/security-experiment.md) · [Tester work](../padded-interleaved-primitive-work/README.md)

```sh
python3.11 -B proof/padded-v2-release-pricing/check.py inspect request.json
python3.11 -B proof/padded-v2-release-pricing/check.py evaluate request.json
python3.11 -B proof/padded-v2-release-pricing/test_check.py
```

The checker binds the proof sources it uses and checks declared numerical
coverage, dimensions, normalization, and exact arithmetic. Evidence digests
identify external premises for review. Validation of the referenced deployment
laws and cryptographic estimates remains part of that review. The calculator
uses the worker-roster theorem's fee. The distinct issued CryptoVerif
polynomial has its own resource and primitive domains. The tests here use
synthetic inputs. [Issued-game expression](../shared-responder-v2/issued-bound-evidence.json)
