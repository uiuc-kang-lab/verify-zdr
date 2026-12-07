# Whole public receipt histories

The replicated CryptoVerif bit-secrecy query already quantifies over efficient adversaries that compute with its public channel outputs. This proof supplies the executable read interface for a public Rust scheduler and final Boolean test. For every callback that implements the verified `Public` interface, the simulator delivers the **complete bytes of each poll**, including short or empty replies. On matching source and game prefixes, it recreates the entire monitored client history. Parsing previous replies, accumulating a hash or choosing the next session using the last byte of several earlier replies all fit the interface. [Executable simulator and reduction](receipt_prefix_simulator.rs) · [Selected game](RECEIPT-HYBRID.md)

## Inputs, output and causal behavior

The callback has fixed auxiliary state and receives a slice of public replies. Each reply contains a session and direction, the effective poll limit and an ordinary Rust byte vector. `next` can halt or choose a session, direction, requested byte count and proposed first write cut from the entire history. `decide` computes its final bit. Public randomness can be supplied as an independent tape in the auxiliary state. Verus checks each implementation’s correspondence to its specification. The supplied `FoldTest` implementation folds every byte into a running XOR used for both routing and its final decision. The theorem is generic over the two callback operations. [Callback interface and example](receipt_prefix_simulator.rs)

The simulator selects the first public raw request ciphertext and the first released receipt on the requested lane. It reconstructs the framed request, the four-byte receipt length and the available digest data. It stops at the earlier of the write cut and the poll limit. A revisit recomputes the accepted-write policy on the history preceding the lane’s first poll and resumes at its actual delivered cursor. `complete` returns both the full history and either orientation of the callback’s guess. Its inputs do not include a plaintext, transport key, private source receipt or challenge bit.

For online use, `poll` takes the public releases available so far. Once it commits a reply, **all of its bytes** agree with the completed experiment on every compatible suffix. A caller indicating closure promises that later releases preserve the selected lane’s first fields. Otherwise a reply is available when the poll limit is filled, the write cut is exhausted, or both first fields are known. A pending poll leaves history untouched. The returned interfaces distinguish an actual close from a missing field that may arrive later. A driver that exposes the time or number of waits to another observer has an additional observable outside this byte history. [Prior causal channel model](CAUSAL-RECEIPT-DRIVER.md)

## Shared discrepancy and computational loss

Take an external bound `N` on committed polls and a per-reply byte cap `B`. Even when a callback switches or revisits lanes, a single lane can reveal at most `H = min(N × B, 2⁶⁴ − 1)` bytes, since proposed write cuts fit in a `u64`. If two public release traces have the same assembled first `H` bytes on every lane, **every** supported callback with the same auxiliary input sees exactly the same bounded history on these two traces. The paired traces may differ in raw bytes outside that horizon. The condition is sufficient and can charge disagreement on an unused lane. The history-equality statement includes lengths, bytes, visited lanes and poll boundaries, before a final predicate is applied.

For a monitored source run, the trace is reconstructed from its reached attempts using the existing report for each first-polled lane. `monitored_run` takes the source and report assumptions as erased proof inputs. If those reports are admissible, there is no first write-policy mismatch and the shared public prefixes agree with the public game releases, the executable result contains exactly the real source history, down to partial socket writes. The result also proves the callback’s chosen bit on that history. [Construction from monitored client reports](../../tee/boundary/src/receipt_channel_trace.rs) · [Production monitor](../../tee/boundary/src/receipt_attempts.rs)

For equally weighted finite arms of positive weight, the application bound is

```text
absolute gap in the monitored source acceptance probabilities
  ≤ B_CV(bit secrecy)
    + Pr[first write-policy mismatch | bit 0] + Pr[first write-policy mismatch | bit 1]
    + Pr[shared public prefixes differ | bit 0] + Pr[shared public prefixes differ | bit 1].
```

Each arm may have its own weighted coupling between source and game runs. The shared-prefix test for fixed trace pairs is independent of the final observer and of which bytes it inspects. For the source construction the chosen scheduler still determines which client attempts were reached and collected; using one probability estimate for every scheduler requires appropriate uniform source coverage. The signed CryptoVerif advantage charges its actual replicated fair-bit query once, taking a common resource envelope for the guess and its final complement. The two game marginals must implement the same admissible driver conditional on the bit, including failures and short sessions; the auxiliary inputs and release labels must be obtainable in the game. The source premises include approved cryptographic contexts and the monitored source semantics. Honest-key ownership, correspondence to actual deployed events, real prefix and write-cut discrepancy rates, and the cryptographic primitive parameters require separate evidence.

With `k ≤ N` committed polls and at most `m` available releases on a completed trace, the simulator performs `O(km + k² + kB)` fixed-word operations in addition to callback execution. It retains at most `k` reply records and `kB` payload bytes, subject to successful allocation. A pending poll can rescan releases and history and invoke the scheduling callback twice. Provisioning, labeling and retaining the public game outputs, any waits, and repeated callback work must be included in the adversary’s budget. Native timing, OS metadata, and an ideal service that generates native traffic for arbitrary private application inputs remain outside this public-prefix theorem. [Normative experiment](../../assurance/security-experiment.md)

Strict Verus verified 774 obligations across five crates, including 32 in the simulator and its callback example. Seven deliberate source changes failed semantic proofs. Independent materialized streams matched 7,168 completed histories and their complemented guesses, 82,432 complete poll replies and 50,037 delivered bytes. The online cases included 15,222 waits and 2,648 decisions before all releases arrived. Changing each of 32 different payload bytes changed the verified callback’s next session and final bit. CryptoVerif reproduced the four packet queries and their selected bit-secrecy bound; releasing plaintext on the receipt channel lost exactly bit secrecy. [Qualification record](receipt-prefix-simulator-evidence.json)

## Replay

```sh
source scripts/env.sh
python3 proof/noise-packets/check_receipt_prefix_simulator.py --phase packet
python3 proof/noise-packets/check_receipt_prefix_simulator.py --phase source
```
