# Exact zero advantage for two handshake encryption terms

The original signed CryptoVerif packet bound contains four encryption-privacy terms. The last two have **advantage exactly zero for real keyed encryption**. Each concerns at most one encryption under a local key, and the plaintext is the empty byte string. This holds at all adversary runtimes, with arbitrary associated data and nonce. The request and response confidentiality terms continue to require estimates. [Original signed bound](../noise-packets/packet_advantage_bound.md) · [Replay and source bindings](check.py)

| Signed slot | Source process | Local query cap | Maximum plaintext | Signed coefficient |
| --- | --- | ---: | ---: | --- |
| 36 | Game 132, responder second-flight payload | 1 | 0 bytes | 2 × #c_init2resp_recv |
| 37 | Game 136, initiator first-flight payload | 1 | 0 bytes | 2 × #c_config_initiator |

CryptoVerif 2.13's selected Noise library defines `AEAD_nonce_all_args/ind_cpa(enc)`. Its left oracle returns `enc(x,d,k,n)`. Its right oracle checks prior answered queries for nonce reuse with a changed plaintext or associated data, then returns `enc'(Z(x),d,k,n)`. The library declares `enc'` an alias for `enc` and defines the interpretation of `Z(x)` as an all-zero string of equal length. At the first and only possible encryption, the table of previous answers is empty. The unique zero-length plaintext is its own zeroing, so the two oracles return exactly the same answer for the same key, nonce and associated data. This reasoning still holds if the caller stops before making a query. The ordered public request and result agree for each choice of coins, hence for any subsequent test and either orientation. An encryption of an empty message produces an authentication tag, which is part of the equal response. [CryptoVerif 2.13 manual and distribution](https://bblanche.gitlabpages.inria.fr/cryptoverif/) · [Pinned library and games](evidence.json) · [Proof](privacy.rs)

The checker regenerates the selected signed experiment with the frozen CryptoVerif tool and library. In Game 132 both definitions of `payload2_1` return `empty_bitstring`, and Game 136 has one such definition of `payload1_1`. It checks every reference to each variable in its game, the exact IND-CPA transformation, the single query, the signed coefficients and inherited time aliases. The concrete 48-byte NK writer supplies a zero-length plaintext slice to its seal operation and puts the sender's public ephemeral key and the 16-byte tag on the wire. Its initiator and responder use this same writer. The result concerns the two oracle comparisons in the signed bound. Other public observations, authenticated decryption, whole-session privacy and deployed input laws retain their own obligations. [Production handshake](../../tee/boundary/src/noise_nk.rs) · [Checked source transport handoff](../noise-packets/source_transport_handoff.md)

## Effect on the existing certificate

The evaluator checks the existing signed certificate and fills these two positions in the original 38-entry primitive assignment. It preserves the nine integrity reductions, the complete-pricing condition, integer packet allowance and both original-policy refusal charges. It checks other supplied estimates on their original time, query and message domains. The two zeros can be used with unknown runtime and message input ceilings because the source proof supplies their actual plaintext domain and the equivalence holds for every time. The effect is independent of a chosen packet target. [Evaluator](price.py) · [Original certificate](../packet-primitive-certificates/README.md)

On the repository's existing two-epoch, three-attempt, 64-command resource vector, this closes two previously unpriced positions of signed weights 4 and 6. With all external estimates omitted, **33 active positions of total weight 104 remain**, down from 35 of weight 114. The previously known ideal subtotal stays the same. The two nonempty-capable traffic encryption positions and all nine ChaCha distinguishing estimates remain open. The real deployment bound also requires evidence for workload, timing, other primitive terms and the application-to-game correspondence. [Resource vector](../packet-resource-frontier/metered-example.json) · [Checked results](evidence.json)

## Replay

With the project's pinned CryptoVerif and Verus tools installed, run

```sh
source scripts/env.sh
python3 -B proof/packet-empty-handshake-privacy/check.py
python3 -B proof/packet-empty-handshake-privacy/price.py scenario.json --fees fees.json --certificate certificate.json
```

The scenario, costs and certificate use the existing schemas. The optional cost and certificate arguments can be omitted for a partially priced result. A sparse proof checkout can pass `--sources /path/to/full/checkout` to both commands. Verification uses one worker and replays both the genuine primitive equivalence and the original generated integer polynomial.
