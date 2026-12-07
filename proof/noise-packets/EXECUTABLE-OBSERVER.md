# Executable adaptive receipt observer

The verified Rust function `guess` takes a public configuration and a completed sequence of labeled CryptoVerif channel outputs. It guesses the fair challenge bit using two polls. Each poll tests one configured byte for equality. The first result selects the session, poll limit, byte offset and comparison byte for the second poll. The guess and its complement are defined on every input slice, including empty traces, duplicate sends and incomplete receipts. [Implementation and theorem](receipt_observer.rs) · [Earlier source observer](RECEIPT-HYBRID.md)

## What the tester reads

The first poll uses the forward lane and the second uses a reverse lane, so their byte cursors both start at zero. The public labels identify the invocation and direction. For each selected lane the tester scans the whole slice once, retaining references to its first initiator-send ciphertext and first receipt. The raw ciphertext comes from the second component of the public send triple. Its four-byte big-endian length precedes its payload. If the receipt is present, the tester reconstructs its four-byte length header and takes digest bytes at offsets 4 through 35 of the already-framed public receipt. A missing request delivers no bytes. A truncated receipt can deliver only its available digest bytes. A comparison past either the accepted-write cut or the poll’s limit returns false.

`same_test` proves this executable decision equals the earlier source reduction’s abstract packet test for every release trace and public configuration. The implementation does two complete scans, uses constant auxiliary storage and allocates no buffers. The party driving the game still has to obtain and label its released fields, supply admissible public parameters and retain its completed trace within the cryptographic resource envelope. The proof covers these two adaptive polls; arbitrary schedules, revisits to one lane, elapsed time and hidden stopping behavior require their own treatment. [Finite channel test](../../tee/boundary/src/receipt_channel_trace.rs)

## Bound for the monitored source

For each secret bit, pair the finite reached-source population with the actual public game-output population for that bit. Each pair carries the same public tester configuration and a nonnegative integer weight. Repetition or splitting of equal atoms is allowed. The two arms may use different pairs and have equal total weight. To interpret the symbolic game term, the game marginals must describe one admissible driver on each value of its fair challenge bit, with its final guess produced on every draw.

For positive total weight, `application` gives the following probability inequality.

```text
|Pr[source accepts | bit 0] − Pr[source accepts | bit 1]|
    ≤ Pr[first source write-policy mismatch | bit 0]
      + Pr[first source write-policy mismatch | bit 1]
      + Pr[queried field agreement fails | bit 0]
      + Pr[queried field agreement fails | bit 1]
      + B_CV(bit secrecy).
```

A pair agrees immediately at a probe offset cut off by the poll or accepted-write limit. Otherwise it checks phase presence and public request length, the one raw ciphertext byte if consulted, and, if reached, receipt presence, availability and the one digest byte. It checks the first probe and the second branch selected from its result. Arbitrarily different ciphertext and receipt contents outside those checks are permitted. This field comparison bounds each former abstract gap in test acceptance. The checker binds the two releases and the game term to CryptoVerif’s `query secret secret_bit [cv_bit]` and its two actual public channels. Its signed success-minus-failure advantage is evaluated for the executable guess and its final Boolean complement under one common resource envelope.

`application_headers` removes the cryptographic term entirely for a useful subclass. Pair the two game populations by common positive-row weight and public configuration. On each of the two reached probes, either a cut prevents observation or both lanes have requests of the same length and a receipt, and the offset is inside the four receipt-header bytes. The complete request, digest and secret key may differ across arms. The game guesses then coincide on every such pair, giving zero cross-arm game advantage. The source write-policy and source-to-game field agreement terms still account for either monitored deployment departing from this profile.

The two arm laws, their coupling, actual write-cut discrepancies, game scheduling and primitive estimates are inputs for a particular deployment. This bound covers the specified byte observer under the selected Noise model. [Game and assumptions](README.md) · [Replicated receipt integrity](../model-decoder/ADAPTIVE-RECEIPT-ORIGIN.md)

The replay verified 682 boundary obligations and 16 observer obligations, and rejected seven source mutations. The executable matched an independent materialized stream on 52,992 byte comparisons, 105,984 adaptive guesses and all 105,984 complements. CryptoVerif proved all four packet queries. Releasing plaintext on the receipt channel lost exactly the bit-secrecy query. The qualification record retains its complete symbolic bit bound and 35 dependent time expressions. [Qualification record](executable-observer-evidence.json)

The finite-program extension verifies arbitrary public budgets, conditional jumps, repeated lanes and partial writes with cumulative cursors. [Finite adaptive receipt programs](FINITE-RECEIPT-PROGRAM.md)

## Reproduction

The packet phase reruns the pinned CryptoVerif game and an altered model that releases the opened plaintext. The source phase strictly verifies the boundary and observer crates, compiles the proved tester, and compares it with an independent Rust implementation that constructs and truncates full byte streams.

```sh
source scripts/env.sh
python3 proof/noise-packets/check_executable_observer.py --phase packet
python3 proof/noise-packets/check_executable_observer.py --phase source
```
