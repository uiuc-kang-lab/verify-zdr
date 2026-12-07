# A measured responder continued by the Noise traffic game

A matched prelude can hand its retained responder to a common randomized continuation. For each fixed feasible public observer, the distinguishing advantage between the real measured application and the ideal length-dummy application is bounded by four terms.

```text
Pr[first measured-prelude mismatch]
  + Pr[real-payload joint view mismatch]
  + shared-bit Noise game bound
  + Pr[length-dummy joint view mismatch]
```

The theorem charges the first term once, even with adaptive provisioning and several epochs in the protected state. The game term occurs once across the entire interaction. These are conditional bounds. The deployment and game distributions that give the terms numerical values still require a reduction. [Verus composition](continuation.rs) · [Verification evidence](continuation-evidence.json)

## What the scheduler and observer receive

The prefix scheduler receives its own tape and the public history. Each measured or ideal transition returns a protected successor and a complete public observation. On a matching transition, the private responder and public observation both agree in their chosen representation. When an arm stops, the continuation receives its retained state and public history. It can use the same adversary tape as the prefix and fresh weighted suffix coins. The final public view includes the full prefix, suffix wire, and side observations. The scheduler and observer interfaces contain no direct access to the protected state. [Prelude transition model](coupling.rs)

The article also supplies a bounded interactive continuation. At each suffix step the public controller chooses an action from the preceding prefix, wire, and side observations. The private step receives that action and the current responder, emits the next observations, and retains a successor. All previous observations survive stopping, including within an otherwise incomplete exchange. Incorporating real I/O requires recording the actual interleaving in those observations, including cuts, errors, timing and authorized side events.

The proof takes the accepting mass of the randomized continuation as a payoff at each prefix leaf. On the first mismatch it charges at most the entire remaining suffix mass. When both protected and public values match, it continues on the same row. A public-only Boolean terminal specializes to the preceding proof's execution. The argument includes zero prefix steps and early stopping. [Original measured-prelude contract](MEASURED-PRELUDE.md)

## Global distributions and normalization

Let `W` be the common positive weight of each finite prelude transition table and `n` the prefix budget. Let `I` be the total weight of the joint initial protected state and public history, `J` the weight of independently sampled adversary tapes and `Q` the weight of fresh continuation tapes. Source acceptance masses are computed over the entire experiment with denominator `M = I J Wⁿ Q`. The all-accepting observer proves that the linked game arms have this same positive mass.

The first hybrid replaces the measured prefix by the ideal prefix under the **same real-payload continuation**. Write `F` for the first-mismatch count summed over initial states and adversary tapes. The prefix contribution is at most `Q F / M`. If every prelude transition has at most `c` mismatching tickets, that term is at most `min(1, n c / W)`. Taking a single prefix cut requires a common representation for all retained live responders and adversary-visible observations at that cut.

The second hybrid uses two couplings of complete public views. For **every** Boolean test, the deployment column of the left table must have the law of the ideal prefix and real-payload continuation, and the right table must have the law of that same prefix and dummy continuation. The game columns must respectively have the global laws of the **same** driver's execution with the shared bit true and false. They include the initial-state, key, prefix, scheduler and suffix randomness. In integer masses, the checked bound is `Q F + mis(left) + eps + mis(right)`. Each mismatch counts a discrepancy in any component of the complete view. The two signed guessing inequalities for the test and its complement supply one `eps/M` term after normalization. A symbolic computational probability bound must be translated to a valid integer-mass bound at this denominator. [Noise packet game and its resource bound](../noise-packets/LENGTH-DUMMY-GAME.md)

Two machine-checked examples explain the scope of the hypotheses. Identical prefix bytes and unequal hidden successors can give the same continuation disjoint observable outputs. A hidden uniform bit `K` makes `K` and its complement identically distributed to every public test, yet fixing `K` gives disjoint outputs. The theorem never requires the computational game bound after fixing a retained secret key or conditioning on a particular accepted handshake. An independent 64-ticket fixture exercises adaptive stopping and all four terms. Its game gap belongs only to the fixture. [Finite example](continuation_vectors.py)

## What a deployment reduction must supply

- A local joint transition table for each admitted measured/ideal prefix state and action, with the correct protected successor and complete public observations. This includes genuine issuance, approved epoch provisioning, randomness, visible delays and failure behavior on the selected platform.
- An implementable continuation on the retained responder and a simulator that generates the dummy arm from authorized leakage. These must account for offer and Noise context, role and record ownership, equal-length alternatives, client request-ID checks, partial writes, receipt eligibility, aborts and side observations. The source sender and packet-format proofs support portions of this identification. The [one-use synthetic responder](MEASURED-PRELUDE.md#a-synthetic-response-on-the-same-measured-channel) uses the very channel returned by the provisioned prelude and checks the dummy ID. Its authenticated-request and output-size conditions still need the correct joint law.
- One resource-bounded game driver whose two whole public-view laws equal the game columns under the shared bit, including any initial-state or key correlations with the offer. The reduction must preserve the real distribution of keys, its secret-dependent outputs and the game restrictions. It must also implement the observer and its complement inside the time, length, session and oracle-call bounds of the recorded CryptoVerif query.
- A correspondence from deployed executions to the two deployment columns, or explicit bounds on their joint mismatches. A finite instruction or scheduling budget and the selected trip from prelude to continuation must cover the experiment being claimed. Nontermination, unbounded observations, native primitive refinement and platform isolation require their own treatment.

The checker replays the full strict strengthened boundary crate and a combined article that includes both prior Verus proof sources. It binds the prior CryptoVerif receipt and inputs by hash. The earlier receipt contains the exact computational expression and its time aliases. The current replay proves the finite transfer and does not rerun CryptoVerif. [Previous game record](../noise-packets/length-dummy-evidence.json)

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_continuation.py --verus "$ZDR_VERUS" --output continuation-replay.json
cmp continuation-replay.json proof/ideal-attestation/continuation-evidence.json
```
