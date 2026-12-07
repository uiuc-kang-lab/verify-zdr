# One challenge bit for an adaptive private environment

The checked theorem compares the application experiments through two executions of one black-box game driver. On the left it compares the source application to the driver's payload arm. On the right it compares the ideal application to the driver's other arm. Within each arm, the comparison includes the full network observations and every honest client's addressed private returns. Across the middle, a guessing advantage bounds the difference in acceptance probability even when the wire bytes differ. [Composition theorem](joint_game.rs) · [Application experiment](../../assurance/security-experiment.md)

## Bound

For a positive finite ticket mass, divide each of the three terms by the common mass:

```text
application distinguishing advantage
    ≤ source-to-game discrepancy in the payload arm
    + common driver's challenge-bit distinguishing advantage
    + ideal-to-game discrepancy in the other arm
```

A discrepancy inside an arm counts the first different public result or, while the public result still agrees, the first different addressed private result. It is measured against that arm's implementation of the game. The middle term uses the repository's fair-bit guess accounting and its reverse. Applying the theorem does not require any probability that ciphertexts in different challenge-bit arms happen to be equal. The two couplings must project to the same law of the driver's initial state and tape, the oracle's initial state and tape, the environment and host strategies, and the output test. Equality of public marginals alone does not establish this condition. [Fair-bit counting](../../tee/boundary/src/receipt_channel_hybrid.rs) · [First differences in one coupling](JOINT-ENVIRONMENT.md)

## Driver interface and cost

The reduction emulates its own private environment. It can use its local state, that environment's command, the host action and its own coins to prepare a query. The oracle receives the query plus its own state and coins. Only its reply goes back to the reduction. The same code processes the reply and produces the environment's public and private observations in both arms. The verifier proves that two oracle implementations giving the same reply for that query give the same next driver state and observations. This driver is separate from the ideal simulator, whose input excludes private commands and private results.

Each executed round issues exactly one query through the abstract oracle interface. The verified query log records the query and its reply in order. It stops with the environment or the tape. The number of queries equals the number of new observation rounds and is at most the tape length. A deployment proof must specify how each query is implemented with legal operations in the packet game and account for their individual costs, the reduction's local computation and the original adversary's own queries.

For fixed-budget fair-bit samplers, the constructive coupling preserves the common driver's full initial strategy, state and coin law on both arms. Each live, matching prefix needs only a bound on the number of possible next random blocks that cause its first public or private discrepancy. The checked sum of these local budgets accounts for earlier stopping and retains the same computational guessing term. [Sampling programs and marginals](causal_trial_sampling.md) · [Conditional discrepancy bound](causal_round_loss.md)

For a reachable round containing an addressed header write, the public mismatch mass splits into disagreement about the accepted header bytes and other public differences, including feedback and recipient. A private reply counts separately only when the two public observations still agree. A calibrated public profile supplies the byte term using the same next random blocks that drive the game. [Header writes in a reached round](header_round_loss.md)

The two arms can now use public-header calibration bounds and addressed callback receipts on the same adaptive histories. Each arm charges a public discrepancy first. While public observations agree, it charges the first unequal addressed private delivery. Under aligned callback inputs and matching surrounding private traffic, one-sided withholding supplies that private term. Across the two arms, the theorem uses one shared observer and game sampling law and charges the cryptographic guessing term once. [Joint application bound](joint_header_callback_bound.md)

## Remaining specialization

The theorem gives a rule for using the packet secrecy result with a private observer. It does not yet identify the chosen driver's oracle with every CryptoVerif interaction, produce the deployment's two within-arm couplings, or establish a numeric advantage. Honest randomness, prelude evidence, model authorization, and the operator-approved artifact still have to be linked to the same execution. [Packet game](../noise-packets/length-dummy-evidence.json) · [Application ledger](../../assurance/APPLICATION-PROOF.md)

## Replay

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_joint_game.py
```

The checker verifies the boundary and the complete article with the pinned toolchain. Its seven negative controls exercise the query count, both discrepancy terms, both game arms and the joint law. [Recorded result](joint_game_evidence.json)
