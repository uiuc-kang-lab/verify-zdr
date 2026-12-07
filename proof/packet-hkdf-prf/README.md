# Noise HKDF privacy from HMAC-SHA256

The selected packet proof makes seven calls to a pseudorandom-function assumption for Noise HKDF. Each call with a quota of **Q** reduces to one ordinary HMAC-SHA256 PRF tester making at most Q queries, plus Q ordinary HMAC-SHA256 PRF testers making at most two queries each. The replacement preserves repeated queries, adaptive messages and early stops. Its ideal output distribution is exact. This gives a way to price the seven original terms using evidence for a common primitive.

| CryptoVerif substitution | Signed positions and times | Quota per local key | Total signed weight on the metered example |
|---|---|---:|---:|
| HKDF2, transport-key split on empty input | 1, 2, 4, 5, 6 at `time_15`, `time_14`, `time_12`, `time_11`, `time_10` | 1 | 16 |
| HKDF1, group input | 10, 13 at `time_7`, `time_5` | 1 + number of client attempts, equal to 4 in this example | 10 |

The checker rebuilds the original signed process and all 140 CryptoVerif games. It checks the seven transformations in games 62, 58, 53, 49, 45, 30 and 26, their original time aliases, query arguments and port coefficients. The Verus theorem substitutes the seven independent bounds into the same generated 38-position expression. The earlier traffic privacy and integrity charges, hash collision and PRF-ODH terms keep their existing values. [Original packet game](../noise-packets/) · [Signed composition](signed.rs)

## The reduction

The actual source runs HMAC with the 32-byte chaining key and the input to produce PRK. It computes T1 as HMAC(PRK, 01) and T2 as HMAC(PRK, T1 || 02). The two labels are individual byte values. The checker stages the original executable HMAC and HKDF bodies and their original primitive contracts. `source_call` invokes that HKDF and relates both returned secrets to the exact extraction and expansion formulas. Independent executable fixtures compare the empty and 32-byte input results with a separate HKDF-SHA256 implementation. [Source](../../tee/boundary/src/noise_nk.rs) · [RFC 5869, sections 2.2 and 2.3](https://www.rfc-editor.org/rfc/rfc5869.html)

First replace extraction under the uniformly sampled chaining key with a random function of the input. The tester asks the challenger only on a first occurrence and computes both expansions locally. A repeated query receives the same pair. Next replace the expansions in order of first occurrence. At slot j the tester asks its one secret-key HMAC challenger for the first and second blocks. The inputs have lengths one and 33 bytes. A random function therefore returns two independent uniform words, including when the first word happens to be all zero. Earlier slots use independently sampled pairs, and later slots use independently sampled PRKs with ordinary HMAC. The target key never enters the public callbacks or local draws. Its challenge uses the same secret key for both calls. If the caller stops before that slot, the tester makes no challenge calls.

The proof constructs a common finite population by the verified fixed-width byte rank and inverse. Each external caller ticket is independent of the challenger's secret coins and selects its policy and final test. Its bit of output can depend on the complete history. The table contains one chaining key and three separate 32-byte coordinates per possible new input. Every assignment has a unique ticket and every ticket decodes back to its original bytes. The two challenge projections at adjacent hybrids give matching complete transcripts on those tickets. A triangle inequality on total accepting counts yields the signed bound at their common denominator. There is no separate birthday surcharge for equal independently sampled PRKs. The replace-one-key argument charges each slot exactly once through the HMAC PRF advantage. [Finite-law proof](reduction.rs) · [Cache, typed input and resource proofs](accounting.rs)

## Work passed to each primitive claim

The extraction tester performs at most 2Q local HMACs. The expansion tester for zero-based slot j performs at most 2(Q − j − 1) local HMACs and draws at most 32(Q + j − 1) local random bytes. These bounds account for stalls and repeated inputs. With D new inputs and D ≤ j, the expansion tester samples two words per new input and makes zero challenge calls. With D > j, it samples two words for each earlier slot and one PRK for each later slot. Its two oracle queries concern the chosen slot alone.

For the 0-, 1-, 32- and 33-byte HMAC messages used here, a 64-byte ipad followed by the message occupies two padded SHA-256 blocks. The 64-byte opad followed by the 32-byte inner digest also occupies two. The reference tester therefore requires four standard compressions per local HMAC. A machine-time bound must also cover the caller, oracle interface, typed encoding, caching, randomness and memory, in the time model of the supplied HMAC advantage. [FIPS 180-4, section 5.1.1](https://doi.org/10.6028/NIST.FIPS.180-4)

The metered example has two epochs and three attempts. It has seven extraction tests of total signed weight 26 and thirteen expansion tests of total weight 56. Across those weighted testers the separate ceilings sum to **168 oracle HMAC queries, 232 local HMACs, 928 local SHA-256 compressions and 5,760 local random bytes**. These sums summarize separate timed tests with independent challenge keys. The release calculator prices them individually. The previous thirteen ChaCha20 testers retain total weight 46. Forty units of other unresolved signed weight remain in SHA-256 collision resistance and PRF-ODH. [Metered inputs](../packet-resource-frontier/metered-example.json) · [ChaCha20 privacy terms](../packet-traffic-privacy/README.md)

## Application conditions

Both HKDF declarations use the **same** CryptoVerif probability name `Pprf`. To substitute into the original expression, the generic certificate covers represented extraction inputs of both sizes, zero and 32 bytes, at the original time and quota. An expansion claim covers both the one-byte label and the 33-byte second query. Both probability orientations must be covered. The typed game needs a uniformly sampled 32-byte salt at its PRF cut, an appropriate input representation, and its uniform output interpreted as the bijective pair of 32-byte words used by the game's split equivalence. Repetition over distinct group names requires faithful encoding. The full-history lemma gives a sufficient criterion via a decoder that recovers the typed name. One local query cannot collide with a previous input. Generic groups and the selected deployment still need evidence for those interpretations, overhead and real HMAC-SHA256 security. The PRF-ODH use of the Diffie–Hellman value remains a separate signed primitive. [Existing 32-byte carrier](../noise-packets/packet_hash_carrier.md)

## Replay and conditional pricing

```sh
python -B proof/packet-hkdf-prf/check.py --sources . --verus "$ZDR_VERUS"
python -B proof/packet-hkdf-prf/price_hkdf.py plan scenario.json
python -B proof/packet-hkdf-prf/price_hkdf.py template scenario.json
python -B proof/packet-hkdf-prf/price_hkdf.py evaluate scenario.json \
  --fees fees.json --certificate direct.json --privacy traffic.json --hkdf hkdf.json
```

The optional files reuse the existing packet certificate schemas. `plan` exports each tester's domain, counts and signed time. `template` leaves the new claims open. The positive fixture supplies exact-rational synthetic envelopes to exercise substitution and both original first-refusal charges. A smaller supported direct HKDF bound is preserved. The CLI checks resource coverage and evidence identifiers. Validity of the referenced evidence remains external. With the checked-in metered inputs, actual HMAC advantages and signed runtime stay open. [Executable tester](tester.py) · [Calculator](price_hkdf.py) · [Checked examples](cases.py) · [Replay receipt](evidence.json)
