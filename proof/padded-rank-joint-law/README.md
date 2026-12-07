# Bounded independent entropy draws for a weighted roster

A worker needs a context rank below the total context weight and a ticket coordinate below its ticket width. The two draws may have different word widths and retry budgets. For each draw, the comparison samples an ordered tape of independent, uniform words and selects the first word below the bound. Exhausting the budget leaves that draw unsuccessful. [Rank law](law.rs) · [Original factorized selector](../padded-roster-sampler/factor.rs)

For a word of `d` bytes, let `S = 256^d`, let `0 ≤ B ≤ S` be the bound and let `k` be the attempt budget. There are `S^k` tapes. Every accepted rank below `B` has the same number of preimages, `C(k)`.

```text
C(0)   = 0
C(k+1) = S^k + (S−B) C(k)
S^k    = B C(k) + (S−B)^k
```

A successful first draw leaves the remaining words arbitrary. Each of the `S−B` rejected first words instead leads to the same retry problem. The final term counts all tapes that exhaust their attempts. These identities include zero bounds and zero budgets. The earlier rank theorem identifies each little-endian byte word with exactly one integer in the word space. [Byte encoding and inverse](../padded-rank-entropy/rank.rs)

For each worker, multiply the context and coordinate preimage counts. Let `K` be the product of those factors across all workers, `M` the original roster mass and `T` the product of the complete tape counts for every scheduled draw. For any mapping of rows to trials and any Boolean vote, the number of successful tapes whose trials pass equals `K` times the original weighted passing count. Exactly `K M` tapes succeed and `T − K M` fail. The proof counts failures at their first exhausted worker. Failure in the context draw leaves its coordinate tape arbitrary, and all workers after the first failure retain their full tape multiplicity. [Weighted roster rows](../padded-joint-schedule/population.rs) · [Product and denominator theorems](law.rs)

These are finite counts over a Cartesian product. Duplicate rows retain their original weights, and zero-weight rows contribute zero. The word encoding is a mathematical representation of entropy already supplied to the selector. Applying the counts to deployed calls requires the declared word widths and budgets, public conditioning compatible with the product law, and fresh, jointly uniform input tapes under that conditioning. Shared streams, correlated retries, device failures and scheduler-dependent selection need their own correspondence or probability bounds. [Provider model and assumptions](../padded-rank-entropy/README.md)

## Reproduce

Use Python 3.11 or later with `cryptography`, Rust 1.100.0 and the Verus release selected by the repository bootstrap. From the checkout root, run the following command after selecting that toolchain.

```sh
source scripts/env.sh
python3 -B proof/padded-rank-joint-law/check.py > /tmp/rank-joint-law.json
```

The checker strictly rebuilds the boundary, privacy primitive, roster, and joint-law crate. It stages the original generic sampler and population proofs used by the rank/roster composition. Four mutations drop retries, reuse the context rank for a coordinate, discard later workers' tapes after a failure, and discard suffix multiplicity after a successful word. The recorded receipt includes each failing proof target, native tool identities and source hashes. When using a container wrapper, set `ZDR_VERUS` to the wrapper, `ZDR_VERUS_TOOLS` to the release binary directory, and `RUSTUP_TOOLCHAIN=1.100.0`. Share the checkout and temporary-directory paths with the container. [Checker](check.py) · [Strict receipt](evidence.json)
