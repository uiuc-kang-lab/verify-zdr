# A packet bound on the unpruned measured experiment

`unconditioned_packet::Program::complete` applies a signed packet bound to the whole deployed prefix distribution and derives the complete application guessing bound. The two packet executions start with the same actual deployed device law, including branches that diverge from the reference device and branches that end without an application handoff. This gives an alternative when a security estimate for the retained protected-state distribution on matching handoffs is unavailable. The public-history-fiber theorem instead uses signed estimates for the survivor-selected challenger law in each reached fiber and pays the prefix mismatch once. [Conditioned packet theorem](conditioned_packet_application.md) [Application theorem](unconditioned_packet_application.rs) · [Measured prefix theorem](measured_application.md)

## Which distribution the reduction sees

For each deployed endpoint `(state, history)`, the theorem constructs `(history, protected challenger state and words)`. Both arms' bootstrap generators must induce that joint law before anyone tests whether two devices matched. The finite setup representations use a common integer-weight denominator, and repeated rows may share an outcome. An independent product of the two marginals generally gives different answers. After the bootstrap, fresh fair suffix bits are independent conditional on the whole joint state. A single port answers every submitted packet call in a run.

One checked Rust reduction handles both port types and both output orientations. Its gate and packet builder take only a slice of public events. On an open handoff, the original packet driver processes adaptive commands and addressed replies. On a closed handoff, the reduction uses the same observer's test of the public prefix and the empty suffix. Complementing the final bit covers both cases. The challenger-owned bootstrap packages the public history, the protected port and its secret words. Only the public history reaches the local callbacks. The proof identifies the acceptance count of this program, summed over its actual bootstrap seeds and fair bits, with the original full measured-device experiment. [Runtime](unconditioned_packet_application_runtime.rs) · [Packet reduction](middle_packet_reduction.md)

A qualifying deployment must generate the specified **joint** distribution using a feasible context and the ordinary public operations available in the selected CryptoVerif process. The challenged process owns the hidden state and randomness. Sampling an independent replacement key, injecting a chosen key into the challenger, inspecting the challenge bit, or passing private bootstrap fields to the local machine would change the experiment. The forward and complemented signed inequalities remain assumptions about this actual global program. Their resource assignments must include the bootstrap's work, its context, the full local-tape calculation, and the primitive estimates at those resource bounds. A type implementing the bootstrap contract and a matching finite distribution establish representation and probability accounting. Using the selected computational result also requires the efficient, online cross-language realization, including any observable timing.

## Transfer to the full application

Let `q = 2^(rounds × bits_per_round)`, `B` be the measured first-mismatch weight, and `M` be the matched handoff weight times `q`. Let `W` be the whole prefix weight times `q`. The exact selected 45-term expression and its two signed assignments give the unpruned packet allowance `E = min(W, floor(W N / D))`, in whole-ticket units.

For packet arm `b`, its full acceptance count is its matched handoff acceptance, plus the common accepted mass on matching closed endpoints, plus a remainder between zero and `qB`. Subtracting the two counts cancels the common closed mass. The absolute difference of the two remainders is at most `qB`. Thus the matched packet gap is at most `min(M, E + qB)`.

With within-arm application bounds `L` and `R` on matched handoffs, the complete application acceptance gap is at most

```text
min(W, qB + L + min(M, E + qB) + R).
```

The outer `qB` covers the two full source-device continuations after a prefix mismatch. The inner `qB` transfers the unpruned game estimate to matched handoffs. Each step charges the divergent prefix mass at most once. Only one shared challenge gap enters. If the matched handoff mass is zero, the suffix charge vanishes and the full bound reduces to `min(W, qB)` without any signed packet, bootstrap-law, or local calibration estimate. A separate theorem, `no_handoffs`, proves this case for arbitrary source worlds and needs no packet implementation. For `W > 0`, divide by `W` for an acceptance probability gap or by `2W` for fair-bit guessing advantage over one half.

The resource proof concatenates the selected packet calls recorded by the program's bootstrap port with the suffix calls. The complete call sequence must be realizable in order in one query-driver instance, with its original enrollment, replication and spent lanes carried to the end. Replaying the sequence proves lane uniqueness and slot bounds. It rejects a prefix and suffix that separately reuse the same channel and lane. For each ordinary and complemented report, seven query ceilings cover the earlier calls plus the conservative suffix schedule for every admitted bootstrap type value and every reply oracle. The final three entries retain the configured replication counts. The per-trace replay establishes that an allowed ordering exists for the modeled calls and identifiers. The implementing context must produce those calls online from the permitted prefix and replies. Realizing their payloads, causal input and output behavior, processing cost and timing in the selected process remains part of the computational premise.

## Finite replay

The finite fixture calls the verified Rust entry point 5,184 times, including both challenge ports and both output orientations. A private packet reply controls a later context request. The fixture also exercises denied handoffs with no secret words, a silent response, zero rounds and stopped rounds.

In the selection example, four equally weighted prefix outcomes publish the same history. The deployed challenger has two seeds of each kind. One outcome diverges only in protected state. Among the three matched handoffs, one seed appears twice and the other once. Each prefix has sixteen fair suffix tapes.

| Count | Real | Dummy or ideal |
| --- | ---: | ---: |
| Packet accepts on all 64 tickets | 32 | 32 |
| Packet accepts on the 48 matched tickets | 32 | 16 |
| Full application accepts on all 64 tickets | 48 | 16 |

Here `E = 0` and `qB = 16`. The inner bound of 16 and the full bound of 32 are both attained. A second example changes only the correlation between public setup and the challenger. The actual joint law gives packet counts of 48 and 16, while the product with the same two marginals gives 32 and 32. Further cases cover clipping to the matched mass, closed handoffs, zero matched mass and total mass zero. The two exceptional application states and all packet ports in this example are finite toys. [Rust fixture](unconditioned_packet_application_fixture.rs) · [Probabilities](unconditioned_packet_application_vectors.py)

Run from the repository root with the pinned toolchain.

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_unconditioned_packet_application.py --verus "$ZDR_VERUS"
```
