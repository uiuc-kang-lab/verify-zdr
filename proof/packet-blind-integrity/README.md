# Blind ChaCha20-Poly1305 integrity in the signed packet bound

Five calls in the signed packet expression ask about one fresh AEAD key with zero encryption queries. For at most `q` adaptive decryption attempts, their integrity advantage is at most `min(1, Δ₀ + q/2¹²⁸)`. Here Δ₀ bounds a single first-success tester distinguishing the first 32 bytes of ChaCha20 block zero from a random function of a 96-bit nonce. The tester receives at most q oracle answers. Its entire computation, including the underlying observer, MAC evaluation, parsing and oracle-interface overhead, must fit the claimed time. The result covers repeated nonce choices, rejection feedback, malformed short inputs and early termination. [Selected CryptoVerif process](../noise/NK-contexts.cv) · [Concrete primitive theorem](primitive.rs)

| Signed call | Outer coefficient in the metered example | Decryption cap | Associated data bytes | Ideal tag contribution |
| --- | ---: | ---: | ---: | ---: |
| 0, time_16 | 4 | 4 | 32 | 16 / 2¹²⁸ |
| 23, time_27 | 2 | 1 | 32 | 2 / 2¹²⁸ |
| 24, time_26 | 2 | 1 | 0 | 2 / 2¹²⁸ |
| 25, time_25 | 2 | 1 | 32 | 2 / 2¹²⁸ |
| 26, time_24 | 2 | 1 | 0 | 2 / 2¹²⁸ |

On the two-epoch, three-attempt workload this prices **24 / 2¹²⁸**, about **7.05 × 10⁻³⁸**, plus five instance-specific block-zero advantages with total coefficient 12. The four encryption-exposed integrity calls retain coefficient 18. Including the earlier exponent and carrier contributions, the known pieces of the conditional signed sum are `354/2²⁵¹ + 6/2²⁵⁶ + 24/2¹²⁸`. For the example's fair-guess target and 2²⁰ packet tickets, the weighted remaining terms must be strictly below 2⁻²⁰ minus that subtotal. These terms consist of the five new block-zero advantages and the remaining original primitive calls with coefficient sum 102. Other workloads retain the original per-call weights and resources. [Worked input](../packet-resource-frontier/metered-example.json) · [Exact estimator](estimate.py)

## Why the adaptive bound holds

The selected CryptoVerif 2.13 library defines Pencctxt as one-key INT-CTXT success in time t, with separate limits for encryptions, decryptions, ciphertext and associated data. With zero encryptions its lookup table is empty and every comparison-game decryption returns bottom. Both signed orientations can change a final vote only if the ordinary verifier first accepts. The selected automatic transformation is `int_ctxt(enc)` with a fresh uniform key and no key-corruption query. The original printed coefficients already account for the two signed guessing orientations. [First-success and arithmetic proof](reduction.rs) · [Signed parent](../packet-resource-frontier/README.md)

For a fixed observer tape and fixed first halves of all ideal block outputs, the all-rejection history determines the next candidate. Its RFC 8439 tag has the form `(Poly_r(AD,ciphertext) + s_nonce) mod 2¹²⁸`. A fixed candidate is accepted for at most one value of its nonce's uniform pad. The proof enumerates all pad tables with their actual product multiplicities. Each individual candidate hits at most a 2⁻¹²⁸ fraction. Induction charges a changed final vote either to the current candidate or to the same observer after a rejection. It imposes no independence on successive verification outcomes. A single nonce and q distinct tag values for one fixed body attains q/2¹²⁸ up to saturation. The proof allows arbitrary test behavior after first acceptance, including dependence on the retained secret and complete plaintext. [Adaptive counting proof](blind.rs) · [Finite witnesses](cases.py)

The numerical corollary fixes the 256-bit key sampler, 20 ChaCha rounds, 96-bit nonce layout and counter zero. It presents the same public observer with the same independent coin law in both experiments. A radix bijection enumerates all ideal first-half tables, and independent uniform second halves supply the tag pads. The resulting finite count inequality has the first-success tester's keyed-versus-random advantage as its only computational premise. The tester stops at the first acceptance, so it never queries payload block counters. These products of finite tables specify probability measures. The estimator and streaming tester do not construct them. [Canonical table encoding](radix.rs) · [Key, nonce and tester instantiation](primitive.rs) · [Streaming tester](tester.py)

## Provider and time scope

The checker verifies the original generated process and library hashes, the selected Cargo features, and the Cargo.lock checksums of the ChaCha20-Poly1305 and Poly1305 crates. Within the frozen transport numerical definition, the proof establishes equivalence of its original `open(key, wire).is_some()` and the same tester for nonce zero and empty AD on every complete wire, including short inputs. The general primitive acceptance rule uses RFC 8439 padded AD and ciphertext followed by their 64-bit little-endian lengths. For key and nonce arithmetic the theorem reuses the original ChaCha initial constants, rounds and byte representation. The ordinary RFC 8439 section 2.8.2 vector exercises nonempty AD and a nonzero nonce against an independent library. [Byte-level equivalence](wire.rs) · [Parent numerical and machine-code scope](../duplex-traffic-keys/README.md)

At length C including the tag and AD length A, a complete test can process `ceil(A/16) + ceil((C−16)/16) + 1` MAC blocks and one full tag comparison. Public format or size rejections may occur earlier. For example, **if** every received wire were bounded by 64 bytes, the five testers would process at most 24, 6, 4, 6 and 4 MAC blocks respectively. The metered input itself supplies no such ciphertext cap. The Python fixture has its own interpreter and arithmetic costs. Production evidence must cover the permitted adversary time plus this reduction's overhead, allowed byte lengths, and uniform fresh keys in the applicable game. General provider equivalence on other handshakes, binary/CPU behavior, observable timing, compromise, deployment randomness and grant approval retain their existing evidence requirements. There is no numerical assumption for real ChaCha20, SHA-256 or any deployment in this receipt. [Source decryptor](../../tee/vendor/snow/src/resolvers/default.rs) · [Prior public-open proof and size domain](../model-decoder/TRANSPORT-PUBLIC-OPEN.md)

## Replay

Use the same Verus binary as the signed frontier, the original CryptoVerif library, the two pinned Cargo archives and Python with `cryptography`. From a complete repository checkout run

```sh
python -B proof/packet-blind-integrity/check.py --verus "$ZDR_VERUS" --check
python -B proof/packet-blind-integrity/estimate.py inspect proof/packet-resource-frontier/metered-example.json
```

The checker also accepts `--sources`, `--library` and `--crate-cache`. The estimator's `assumptions` mode emits the five exact per-domain ChaCha questions. With independently justified answers, `transfer --block-certificate FILE` returns an ordinary #447 assumption document and evaluates its application envelope. An optional `--frontier-certificate FILE` preserves any tighter existing leaf upper bounds. Missing positive block-zero bounds remain unresolved. The original packet term enters the application once. [Replay and controls](check.py)
