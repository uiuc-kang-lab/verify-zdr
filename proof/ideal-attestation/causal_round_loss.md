# Conditional first-discrepancy budgets

The application bound can accept a budget for one round at a time. Fix a positive-weight initial setup, a source or ideal arm, and the raw coins seen so far. Run both worlds until the end of that prefix. A local obligation arises only if their public and addressed private observations still agree and the environment asks for another step. For each of the two difference classes, bound the number of next coin blocks that cause the first difference of that class. A block that changes both interfaces contributes to the public class once. Every earlier matched observation, including private replies used by the environment, remains available to the strategies. [Proof](causal_round_loss.rs) · [Joint experiment](JOINT-ENVIRONMENT.md)

With **w** fresh fair bits per round, each prefix has **2ʷ** equiprobable extensions. A local numerator of **q** at a reachable prefix therefore means a conditional probability bound of **q / 2ʷ**. Budgets may depend on the initial setup, arm, round, class and whole past raw prefix. Stopped and previously differing branches incur zero new charge. The checked recurrence multiplies the old cumulative numerator by **2ʷ**, then adds the local budgets over matching active prefixes at that depth. This preserves the mass of all unused randomness after a stop or first difference. The proof permits inter-round dependence through the state and earlier randomness. [Causal tape construction](causal_trial_sampling.rs)

The checked application theorem sums the weighted public and private budgets in the source arm, the single shared-bit guessing term and the corresponding budgets in the ideal arm. The common denominator is the total initial weight times **2** raised to the number of fresh bits in the whole bounded run. Zero rounds yield no discrepancy. A zero-width round has one deterministic coin block and can still produce a discrepancy. A deployment application must supply the causal samplers, the actual local estimates and the game advantage in these same units.

An independent enumerator exercises a three-round, two-bit example with weighted setup, adaptive private feedback, early stops and public and private first differences. Among 256 weighted tapes it finds 188 first public differences and three first private differences. It compares direct full-history enumeration to the conditional recurrence. It also checks zero-width and zero-round runs. [Finite example](causal_round_loss_vectors.py)

Run from the repository root with the pinned toolchain.

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_causal_round_loss.py > /tmp/causal-round-loss.json
cmp /tmp/causal-round-loss.json proof/ideal-attestation/causal_round_loss_evidence.json
```
