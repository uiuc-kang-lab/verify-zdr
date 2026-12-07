# The Game 9 PRF-ODH term for Noise NK

The original packet proof has one signed `pPRF_ODH(time_1, n_S + 2, 1 + n_S)` term, multiplied by `2 · #c_config_initiator · n_C`. Its key combines the initiator ephemeral exponent and the responder static exponent. This article reduces that term to one **DH-Extract** assumption with a caller-chosen 32-byte HMAC salt and one ordinary HMAC-SHA256 PRF term per possible fresh target salt. On the selected metered vector the coefficient is 12 and the two query limits are five and four. The reduction leaves both the computational security of DH-Extract and the timed HMAC advantages open. [Signed probability theorem](probability.rs) · [Original CryptoVerif application](../noise-packets/length-dummy-evidence.json)

## What the residual assumption gives the tester

For independent exponents `a,b`, the tester receives both public powers. On an adaptively chosen 32-byte salt `s`, its target oracle returns either `HMAC(key=s, input=encode(DH(a, pub(b))))` or an independent uniform 32-byte value for this salt. Repeated salts return the same value. Both worlds keep two related-DH oracles. An admissible query names a lane, a peer and a salt. The oracle calculates the shared point under that lane’s exponent and, for a non-target point, returns the genuine **complete two-word HKDF** output. If the point equals the target shared point, the primitive interface returns the filtered result. The bound uses one combined side-query quota and covers both signed advantage orientations. The HMAC key in DH-Extract is chosen by the caller. Applying an ordinary secret-key HMAC PRF assumption to that step would change the experiment. [Experiment](experiment.rs) · [Reference tester](tester.py)

The library’s multi-instance equivalence recognizes an equivalent opposite public peer and, for an uncompromised target pair, routes its request through the same salt-indexed target table. The separate forwarding theorem runs a public wrapper over the filtered primitive. It proves that routing an equivalent peer to a direct target request keeps the original public query tag and actual reply, preserves every adaptive prefix, and respects both primitive quotas. The public equivalence predicate must agree with equality of the resulting typed shared points on the represented group domain. The original CryptoVerif game change handles compromises, other key pairs, replication and its own aborts. The new theorem discharges the single-pair primitive term arising from that change. It includes the original multiplier once. [Forwarding theorem](forwarding.rs) · [Library description of the stronger PRF-ODH variant, section VI-B](https://bblanche.gitlabpages.inria.fr/publications/BlanchetCSF24.pdf)

## Why five ordinary HMAC tests suffice

The extraction tester expands every fresh target PRK with the two actual Noise calls, first on `01` and then on the first 32-byte output followed by `02`. It forwards permitted side requests to the full related-DH ports. The first hybrid replaces only the target extraction results. After that step the target PRKs are independent of the exponent draws and caller coins. An ordinary HMAC tester can sample the two original exponent draws locally and answer all permitted side requests itself.

The remaining hybrids replace the target slots in order of first occurrence. For slot `j`, earlier slots use independent random pairs, the selected slot calls the challenge oracle, and later slots use locally sampled PRKs. The selected oracle sees two distinct messages of lengths 1 and 33 even though the second depends on the first reply. A random-function oracle therefore gives two independent words. The input cache belongs to the whole run, including routed target queries. The slot-isolation lemma removes any dependence of the tester on its challenge key or on the unread portion of the coupling tape. An early stop, refusal or repeated salt may save work. The finite-probability proof counts the same two independent exponent tickets, independent caller ticket and uniform hybrid tape in each world. It compares the resulting entire observed transcript under a common decision function. [Finite experiment](probability.rs) · [Earlier effective two-query HMAC test](../packet-hkdf-prf/reduction.rs)

For a five-target/four-side experiment the exact signed inequality is `12 ε_mm ≤ 12 ε_extract + 12 Σⱼ ε_HMAC,j`. Each term has its own tester and time overhead above `time_1`. Across the newly introduced HMAC testers the signed weight is 60. The twenty HMAC testers already present in the previous calculator retain their separate workloads and total signed weight 82. [Calculator](price_odh.py)

| Tester | Residual or ordinary challenge calls | Local HMAC calls | Local SHA-256 compressions | Additional work |
|---|---:|---:|---:|---|
| DH-Extract | ≤5 target PRKs and ≤4 complete related replies | ≤10 | ≤40 | Public filtering and bookkeeping |
| HMAC slot 0 | ≤2 | ≤20 | ≤80 | Two public powers, ≤4 side DH calculations and ≤128 slot-randomness bytes |
| HMAC slot 1 | ≤2 | ≤18 | ≤72 | Same DH caps and ≤160 bytes |
| HMAC slot 2 | ≤2 | ≤16 | ≤64 | Same DH caps and ≤192 bytes |
| HMAC slot 3 | ≤2 | ≤14 | ≤56 | Same DH caps and ≤224 bytes |
| HMAC slot 4 | ≤2 | ≤12 | ≤48 | Same DH caps and ≤256 bytes |

Each ordinary tester also samples two exponents. The randomness bytes in the table cover its other target slots. With the signed weight, the six testers account for up to 1,080 local HMACs, 4,320 local SHA-256 compressions, 120 HMAC oracle calls and 240 side DH calculations. The DH-Extract tester uses the residual challenger for its related replies, so those replies are excluded from its ten local HMACs. These are sums of separate tester budgets. Evaluating the actual oracles, sampling, public-equivalence checking, caching, observing and the rest of the adversary need applicable time bounds. [Resource proof](experiment.rs) · [Independent finite checks](cases.py)

## Applicability and replay

The reduction needs a feasible sampler implementing the original two independent exponent draws, the public peer equivalence test for the selected domain, lossless 32-byte interpretations of salts and typed shared values, and the two-word representation of the uniform output. The X25519 and HKDF fixtures use ordinary keys and three enrolled public points. A separate synthetic fixture exercises distinct public names for equivalent peers. The tests cover both side lanes, repeated salts, adaptive feedback, equal PRKs from different fresh slots, early stop and exhausted quotas. The article supplies no numerical estimate for the real DH-Extract or HMAC games. A full random oracle or a Diffie–Hellman assumption under a different oracle interface would require a separately justified transfer. [Native Noise HKDF source](../../tee/boundary/src/noise_nk.rs) · [Security assumptions studied by Brendel et al.](https://www.felixguenther.info/publications/C_BFGJ17.pdf)

```sh
python -B proof/packet-odh-extract/check.py --sources . --verus "$ZDR_VERUS"
python -B proof/packet-odh-extract/price_odh.py plan scenario.json
python -B proof/packet-odh-extract/price_odh.py template scenario.json
python -B proof/packet-odh-extract/price_odh.py evaluate scenario.json \
  --fees fees.json --certificate previous.json --privacy traffic.json --hkdf hkdf.json \
  --hashes collision.json --odh odh.json
```

The calculator accepts the existing primitive-certificate scenario and original packet attachments. Each new envelope must cover its exact domain, queries and signed time plus reduction overhead in the same units. Evidence identifiers point to externally justified bounds. A null claim leaves the term open. A tighter direct bound continues to apply, and the original two first-refusal charges survive the substitution. The strict positive check uses one Verus worker and `--no-cheating`. The checker also reruns the original signed CryptoVerif proof, requires proof failures on targeted mutations and checks synthetic pricing against the existing signed calculator. [Replay receipt](evidence.json)
