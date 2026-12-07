# Traffic encryption privacy from the ChaCha20 block function

For one encryption under a fresh local key, the advantage of distinguishing the submitted plaintext from an encryption of an equal-length string of zeroes is at most the **sum of two single-key ChaCha20 full-block PRF advantages**. One tester encrypts the submitted message and one encrypts its zero string. Both return the ordinary ciphertext and its complete Poly1305 tag. With the truly random block function, the two observer distributions agree exactly.

The selected CryptoVerif substitutions are positions 34 and 35 of the original 38-position expression. The checker regenerates the signed process, replays all 140 games, and checks the complete send-configuration definitions, argument occurrences, fresh key declarations, replacement lines, time aliases and repeated-nonce events. Both source senders use nonce zero and empty associated data. Both can select an original or length-matched dummy message under the secret bit. The bounded caller has `n_M = 1`; the privacy oracle's repeated-nonce check has no previous answered call for that key. The result also covers a policy stopping before its call. [Signed packet process](../noise-packets/) · [Public send and receive guard](../packet-uniform-size-guard/)

| Signed term | Guarded sender plaintext ceiling | Local block queries per tester | Source Poly1305 blocks per tester | Signed weight on the metered vector |
|---|---:|---:|---:|---:|
| Game 122, `plaintext_4`, `time_35` | 16,401 bytes | 258 | 1,027 | 4 |
| Game 127, `plaintext_7`, `time_36` | 61,450 bytes | 962 | 3,842 | 4 |

## Why the ideal charge vanishes

The block API takes a 96-bit nonce and a 32-bit counter and returns all 64 bytes. Counter zero supplies the one-time Poly1305 material. Counters 1 through the rounded payload length supply the stream. `actual` reconstructs the response of the existing cipher and MAC from exactly those table entries, in order. `unique_points` proves that the counter cast preserves distinctness on the admitted payload range. `sender_wire` connects this same computation to the previously verified numerical source seal on both plaintext choices for the actual zero-nonce, empty-AD sender. [Parent cipher, MAC and block interface](../packet-exposed-tester-work/blocks.rs) · [RFC 8439, sections 2.3 and 2.8](https://www.rfc-editor.org/rfc/rfc8439.html)

A uniform random function returns independent uniform 64-byte strings at those distinct points. `population` enumerates every bit of every queried block with equal multiplicity using two branches per bit. Bit packing and unpacking are proved inverses. Conditional on the caller's prior history, its plaintext is already fixed. XOR its bytes into just the corresponding payload block coordinates. Leave the authentication block, unused final-block bytes and unused common-horizon bits intact. The paired output has exactly the same ciphertext, nonce, AD and tag. `balanced` exchanges the two children at each masked bit and proves exact equality of acceptance counts for every observation.

`application` incorporates a finite weighted law of caller state, retained private coins, the caller's query choice, early stops and a common subsequent test. The key law is sampled independently of those inputs. Each accepting count uses the same denominator, equal to caller mass times key mass times the common random-bit population. Taking the absolute difference yields the two single-key real-block versus random-function tests. Pricing requires positive probability denominators and the intended fresh uniform key law. A full-block PRF already compares to the specified random function, so this reduction adds no birthday or permutation-switching term. A PRP or truncated-output envelope would require its own reduction. [Strict article](traffic.rs)

The checked signed theorem substitutes these counts directly into the regenerated `reported` expression, with separate caller state, query program, observations and key population for each traffic role. Common-denominator scaling and the two original signed coefficients are explicit. All other positions are preserved. [Signed composition](signed.rs)

## Pricing conditions

The generic signed call `P_enc(time, N, maxlength(x))` bounds plaintext length and omits an AD length parameter. The actual generated sender uses no AD. To replace the **generic signed bound**, the caller must supply an applicable RFC 8439 interpretation for all admissible AD, or a common public rejection on unsupported inputs, and a time bound for each complete tester on that domain. A public rejection must leave an identical observable result in both arms and use no more than the priced work. The 64-bit RFC AD length field admits up to 2⁶⁴−1 bytes. For plaintext ceiling L and AD ceiling A, each tester uses at most 1 + ceil(L/64) full-block calls, 1 + ceil(A/16) + ceil(L/16) MAC blocks, A + L authenticated field bytes and L + 16 returned bytes. Each time includes its own original signed time plus the tester's complete overhead in the same time unit. Overhead evidence covers initialization, validation, data handling, Poly1305, return and any rejection paths, with the oracle-cost convention used by the claimed PRF envelope. The logical operation counts alone provide no duration.

For conditional pricing, the CLI accepts an independently supported interpretation identifier, complete overhead bounds, and two individually scoped absolute PRF advantage bounds per traffic term. The checker enforces their subject, mode, primitive, time, query count and generic AD coverage. Evidence identifiers are references supplied by the caller. Assessing the referenced evidence and its applicability to the deployment remains external. Uncovered terms stay unresolved. A smaller independently supported direct AEAD bound continues to apply. The original guarded sum and two first-refusal charges are recomputed by the predecessor's 38-position arithmetic. [Certificate and calculator](price_traffic.py)

For the existing metered resource vector, before supplying rates or advantages, 33 positions with total signed weight 104 still require evidence. The two traffic positions account for eight units of that weight. When both use the new two-tester reduction, their four PRF bounds have total weight 16. The five older blind integrity estimates and four exposed integrity estimates retain their distinct tester times and total signed weight 30. The remaining unknown terms have weight 66. The common ideal subtotal stays unchanged. None of these counts establishes a numerical advantage for real ChaCha20 or a deployment packet probability. [Metered resource vector](../packet-resource-frontier/metered-example.json) · [Zero-charge handshake privacy](../packet-empty-handshake-privacy/)

## Replay

Run from the repository root with the pinned Verus, CryptoVerif, Python and cryptography installed.

```sh
python -B proof/packet-traffic-privacy/check.py --sources . --verus "$ZDR_VERUS"
python -B proof/packet-traffic-privacy/price_traffic.py plan scenario.json
python -B proof/packet-traffic-privacy/price_traffic.py template scenario.json
python -B proof/packet-traffic-privacy/price_traffic.py evaluate scenario.json \
  --fees prior-fees.json --certificate prior-certificate.json --privacy traffic-claims.json
```

The scenario and optional prior files use the existing primitive certificate schema. A null claim leaves the position open. The synthetic certificate case exercises exact-rational substitution only. Ordinary executable checks compare both message choices with an independent implementation on the RFC 8439 section 2.8.2 vector, compare the coupled complete outputs on partial and full blocks through both source ceilings, and run a no-query caller. Semantic mutations cover altered authentication material, block-zero reuse, preserving the wrong plaintext, deleting a hybrid cost and dropping a block query. [Executable testers](tester.py) · [Checked cases](cases.py) · [Replay receipt](evidence.json)
