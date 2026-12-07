# Sampling the client's challenge and ephemeral

On the [frozen Linux ARM64 client](../../experiments/arm64-client/README.md), a completed pair of calls returns the first 32 fresh OS bytes as the challenge and the next 32 as the raw ephemeral secret. Arbitrarily many short reads and interrupted calls can occur. The public continuation can choose its entire second read schedule after seeing the challenge. [Native loop and consumer results](README.md) · [Finite sampling proof](sampling.rs)

## What is counted

Fix prior public history `h` and a public schedule policy. The first schedule can depend on `h`. The second can depend on `h` and the returned challenge. Each schedule records the backend and the ordered return/errno observations for that call. Linux errno affects classification only when the return is −1. A successful log ends exactly at the full 32 bytes. An extra event after success, a prematurely ended log, an oversized return, zero or a non-retry error cannot give that log a successful interpretation.

The checker translates the read-progress and interruption predicates from the Verus source into the actual bit-vector conditions checked on each linked OS loop. More formally, `exact_fill` proves by induction that a successful log consumes precisely the requested prefix and leaves the rest of the tape intact. `exact_pair` composes two such executions, including the challenge-dependent second schedule. The byte interpretation assumes each successful native OS read supplies its reported bytes in order and preserves the already written prefix.

Call a challenge admissible when both schedules complete for that challenge. The proof uses the existing finite base-256 rank and inverse, and the production X25519 clamp and inverse lemmas. [Finite nonce alphabet](../../tee/boundary/src/challenge_sampling.rs) · [Production clamp](../../tee/boundary/src/noise_encoding.rs)

| Result or condition | Number of 64-byte OS tapes |
| --- | ---: |
| One specified admissible challenge and raw ephemeral | 1 |
| One specified admissible challenge, any raw ephemeral | `2^256` |
| One specified admissible challenge and valid clamped ephemeral | 32 |
| A completed pair for a non-admissible challenge | 0 |

`raw_forward` and `raw_reverse` give the unique index of each successful raw pair. `conditional_forward` and `conditional_reverse` number the entire continuation set after a challenge is revealed. `mixed_forward` and `mixed_reverse` number exactly the 32 raw inputs giving each challenge and clamped ephemeral. The challenge keeps all 256 bits. The five discarded clamp bits belong to the ephemeral alone.

## Interpreting probabilities

If the next 64 OS bytes are jointly uniform conditional on prior public history and the chosen public scheduling policy, one specified admissible raw pair has mass `2^-512`. A specified admissible challenge and valid clamped ephemeral have mass `2^-507`. Those are probabilities of completing with that particular result. They normalize across the entire output space when every challenge is admissible.

Once an admissible challenge is public, the `2^256` possible raw continuations remain equally likely under the conditional fresh-byte assumption. The raw and clamped ephemeral then have probabilities `2^-256` and `2^-251` per value. An already revealed challenge is fixed in this conditional view. `selection_example` proves that a public policy may complete only for one chosen challenge. Observing success under that policy identifies the challenge, even when the original tape was uniform.

Across sessions, `observed_challenge_collision` connects two equal challenges returned by these successful read loops at distinct positions to a collision on the underlying finite challenge tape. It applies even when either later ephemeral read fails. Under the uniform independent challenge-tape law, the existing birthday bound gives at most `q(q−1)/(2·2^256)` for a collision observed among up to `q` positions. The indices may be chosen after the challenges are seen.

The Linux CSPRNG's conditional law remains a platform premise. If externally generated return lengths or failures depend on private byte values, the corresponding byte-law premise must be justified for the selected public history. Termination, public-key distribution after scalar multiplication, and the complete interactive security game remain separate.

## Replay

```sh
source scripts/env.sh
python3 proof/client-entropy/check_sampling.py /path/to/nitro-client --controls
```

The independent verifier crate includes the repository's complete finite nonce module and the original, byte-for-byte slice containing the clamp, its executable implementation and both inverse proofs. Verus verifies their bodies together with the sampling proof under `--no-cheating`. The checker replays the frozen ELF provider, both linked calling sites and their byte-copy contracts. It then checks the Verus return predicates against the same decoded native loops. Seven source mutations must fail semantic Verus obligations. Changing the retry errno or refusing one-byte returns must produce counterexamples for each native loop. [Checker](check_sampling.py) · [Replay evidence](sampling-evidence.json)
