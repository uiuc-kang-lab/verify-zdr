# Sampling the two application couplings online

The shared-bit application bound now has a constructor for both of its finite couplings. Choose a weighted public or private initial setup before sampling fresh bits. That setup fixes the environment and host strategies, the final test and the initial states in the source, ideal and game experiments. The two game arms use the same sampler and the same distribution of setups. A setup can contain correlated initial state. The only uniformity assumption in the construction concerns the new fair bits conditional on that setup. [Sampling and application theorem](causal_trial_sampling.rs) · [Original shared-bit bound](JOINT-GAME.md)

In each within-arm comparison, the game receives the original fair tape. To construct the other column, the coupling can flip the next bit according to any function of the setup and the preceding raw bits. This function can use an earlier private result computed from those bits. There is a prefix-by-prefix inverse. Consequently every bit string of a given length occurs with precisely its original weight, even for tests of the *entire* tape. Looking at the current bit before choosing whether to flip it could force the output to zero. [Finite fair tree and inverse](causal_coin_tree.rs)

A bounded trial specifies its round limit and its number of fresh bits per round. The source, ideal and common driver can interpret those bits differently. At round `i` each interpreter sees the prefix ending at the current round. Extending a tape cannot revise either column’s earlier draws. A stopped environment keeps the weight of its unused coins. With initial mass `W`, `n` rounds and `w` bits per round, the common denominator is `W × 2^(n × w)`. The zero-round and zero-width cases are included. The theorem preserves complete trial laws, including initial states, the environment and host strategies, private observations through the trial evaluator, and correlations in either column. Separate public marginals would be insufficient.

For source and ideal sampling programs of this form, `sampled_application_bound` charges the source-to-game joint discrepancy, the single shared-bit guessing advantage, and the ideal-to-game joint discrepancy. The theorem derives the required game and experiment marginals from the sampler construction. An instantiation still has to identify the deployed sources of entropy and feedback, relate each sampling program to the deployed semantics and bound the within-arm failures. The coin coupling is a mathematical comparison. Only the authorized interface to the ideal functionality supplies information to the simulator. The packet game still requires a feasible driver with its actual time and query budget.

In the executable witness, two initial setups have weights one and three. Each branches over 256 tapes of eight bits. The genuine packet dispatcher handles registered requests, a repeated command and a private reply that influences the next context. Across 512 complete trials, all four projected trial and observation distributions match a separate enumeration. Each projection produces 80 distinct histories. Letting the mask read the current bit changes the endpoint distributions. The oracle in this finite fixture is a test implementation. [Packet dispatch and finite witness](causal_packet_vectors.rs)

Run the clean checker from the repository root with the pinned toolchain.

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_causal_trial_sampling.py > /tmp/causal-trial-sampling.json
cmp /tmp/causal-trial-sampling.json proof/ideal-attestation/causal_trial_sampling_evidence.json
```

[Checker and semantic mutations](check_causal_trial_sampling.py) · [Finite scheduler witness](causal_packet_vectors.rs) · [Qualification record](causal_trial_sampling_evidence.json)
