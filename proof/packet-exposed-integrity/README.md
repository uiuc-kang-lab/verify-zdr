# Integrity after one encryption

The selected packet proof contains four local integrity games with one encryption. For one of these games, let `q` be the number of decryption queries. Let `d` be the maximum number of RFC 8439 Poly1305 blocks in the one authenticated encryption or in any complete, provider-supported candidate. Under a uniform random function at the ChaCha20 block interface, the probability of a novel acceptance is at most

```text
min(1, q * max(2^-128, 8d / 2^106)).
```

The real primitive bound adds the distinguishing advantage of one tester against the keyed 20-round IETF ChaCha20 block function. Its inputs are the 96-bit nonce and the 32-bit block counter. The same random function supplies both halves of block zero and all payload-stream blocks. The tester needs at most `1 + ceil(plaintext_max/64) + q` block queries under one uniform 256-bit key. It can stop on the first novel tag acceptance. Exact earlier outputs return the saved plaintext in both games. This gives the original signed primitive a concrete information-theoretic term. Charging the real ChaCha tester requires its actual time domain, including the observer, table lookup, parsing, stream, MAC and memory costs.

## Worked signed leaves

The original signed process has SHA-256 `9027c2584ff9a1e7f012b659d84ab288f9209d18fc4bfc82f19a4eaf64931215`. The checker replays CryptoVerif and reads every definition of the selected lengths in games 78, 85, 90 and 114. The resource vector comes from the earlier metered example with two epochs, three attempts and 64 commands. Each row inherits its own CV time argument.

| Leaf | Weight | Open cap | Encrypt plaintext cap | Received wire cap | AD | MAC degree | Block queries |
|---|---:|---:|---:|---:|---:|---:|---:|
| 19 request | 4 | 1 | 16,401 | 16,417 | 0 | 1,027 | 259 |
| 21 response | 4 | 1 | 61,450 | 61,466 | 0 | 3,842 | 963 |
| 22 second flight | 4 | 1 | 0 | 16 | 32 | 3 | 2 |
| 30 first flight | 6 | 3 | 0 | 16 | 32 | 3 | 4 |

The weighted ideal contribution is **156,336 / 2¹⁰⁶** (about 1.93 × 10⁻²⁷). The two handshake leaves contribute 528 / 2¹⁰⁶. The encrypted handshake plaintexts are literally empty in those intermediate games. The traffic senders select an original or padded-dummy input. The table requires a single program that enforces the listed byte maxima in every intermediate game, including both choices of outgoing traffic plaintext. The checked source send and receive limits give the figures. Enrollment of that complete program, dummy-length representation and its execution law are separate requirements. The bare public CV ports admit arbitrary bitstrings.

A second worked result uses only the fixed provider's successful-input ceiling. RustCrypto 0.10.1 rejects encryption and decryption bodies for which integer division by 64 is at least 2³²−1. For its admitted encryption inputs and its public malformed/oversize rejections, every processed body has at most 274,877,906,879 bytes. This gives **4,123,168,603,792 / 2¹⁰⁶** (about 5.08 × 10⁻²⁰) without the application frame ceilings. Using the provider to interpret the CV encryption output requires the encryption inputs to be supported. Both figures assume the selected fixed AD widths. The four real block-function advantages enter with weights 4, 4, 4 and 6. Neither numerical figure estimates their values. The five zero-encryption leaves retain the separate accounting from the blind-integrity proof. All leaves reside inside the same packet middle term.

## Why a single exposed tag can be counted

Fix the independent observer tape and ideal payload-stream blocks. The reference process rejects each new candidate and returns the saved plaintext for an exact prior encryption indexed by ciphertext, associated data and nonce. Its choices before encryption determine whether encryption occurs and which plaintext, AD and nonce it uses. After encryption its remaining choices on this path depend on the tag actually returned. Early stops, replay feedback and decryption before encryption are allowed. A difference in the complete Boolean vote requires a novel, accepted candidate on that path. The proof admits an arbitrary continuation after the first such success. With the ordinary caps, `q+2` steps suffice for one encryption, `q` opens and a terminal vote.

For a candidate before encryption, the relevant pad is uniform at fixed multiplier. This case is counted before conditioning on any future published tag. For a candidate after encryption, fix the published tag `u`. At the exposed nonce there is exactly one pad `s = (u - H_r(original)) mod 2^128` for each clamped multiplier. Every multiplier therefore still has its original uniform weight. A different nonce retains an independent uniform pad even when the observer selects that nonce from the visible tag. These are statements about the reference path. Conditioning on previously failed secret checks can change the secret law.

At the exposed nonce, an identical authenticated input has a unique tag. A change of AD or ciphertext changes the canonical MAC input, including its two 64-bit length fields. Each full block contributes the integer `2^128 + LE(block)`, between 2¹²⁸ and 2¹²⁹−1. As a result, some positive-power coefficient of the difference polynomial is nonzero modulo the prime `p=2^130−5`, even if the two messages have different block counts.

Let `z` be the observed tag difference modulo `2^128`. If the new tag verifies, the signed difference of the two field representatives has the form `z + (j−4)2^128` with `0 ≤ j < 8`. Each choice changes only the constant coefficient of the difference polynomial. HOL Light proves primality and bounds each polynomial's roots by its degree. It then bounds their union, including intersection with the clamped support, a union over publicly chosen query slots, and the joint population summed over every published tag. For uniform 128-bit first halves the clamp has exactly 2¹⁰⁶ distinct results, each with 2²² preimages. The checker enumerates all 256 possibilities in each byte position and multiplies the independent counts. Verus proves that splitting the actual bit mask into bytes preserves its low byte and remaining word.

For each query ordinal, whether it precedes the first encryption is determined on the reference path before the first tag is returned. Apply the pre-exposure estimate there. Otherwise condition on the tag and use the fresh-pad estimate or the polynomial estimate according to the selected nonce. Averaging over the independent choices and taking the union over ordinals gives the displayed bound. This conditioning and averaging argument is provided here. Both kernels use the same increasing-degree partial sum and signed lift, and the checker compares their field and tag moduli. The checked components are the stopped observer implication, the tag-independent number and identity of the queries before issuance, tag sufficiency for the reference path, source MAC algebra, finite root counts, and the numerical source/parameter bindings. The proof does not mechanize a general computational oracle implementation or a runtime compiler refinement.

## Replay

Use the toolchain and Cargo cache pinned by the parent receipt. The repository root supplied to the checker must contain the pinned source and CryptoVerif tool. Select the installed HOL Light source, OCaml environment and Verus binary as in the existing proof setup.

```sh
python -B proof/packet-exposed-integrity/check.py --sources "$PWD" \
  --verus "$ZDR_VERUS" --cargo-cache "$CARGO_HOME/registry/cache" --hol "$HOLLIGHT_DIR"
```

The cold HOL replay loads the stock libraries. The same article and negative control also run in the existing checked ring checkpoint with `--hol-fifo`, repeated `--hol-include` paths and `--hol-shared` on a directory visible to that process. Verus uses one worker and the no-cheating option. The receipt distinguishes the two size domains, records the original transformed binders and per-key query limits, and preserves the unspecified computational and deployment terms. The small finite tests use synthetic scalar observations with a 6-bit tag. They check exact pair populations, the known replay, early successes and decisions after one published tag.
