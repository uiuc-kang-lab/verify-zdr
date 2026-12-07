# Pooling response-header predictions by public information

A responder can now use one header profile for several hidden execution prefixes. The reference distribution is calibrated at the information the responder sees when it commits to an offer. Individual hidden prefixes in that group can have different next-write distributions. [Grouped proof](header_public_groups.rs) · [Ordinary response-header transfer](header_round_loss.md)

At round **k**, the proof starts from the actual causal law of the initial setup and its **k** prior blocks of fair coins. A matching, active prefix joins a group when its public host history, current public environment signal and host command equal that group's key. Private replies may influence the environment's next signal. The realized signal is part of the key. The setup, private replies and raw tape are absent from the policy input. The same policy applies to all members. [Joint environment](joint_environment.rs) · [Sampling law](causal_trial_sampling.rs)

For each such prefix, the proof takes the eligible positive response-header transfers from its next fair block. It multiplies every retained row's block weight by the hidden prefix's ticket weight. A public profile is admissible when the sum of its tickets for each acknowledged byte string equals the pooled weight for that string. Rows may be reordered, split, merged, or inserted with zero tickets. Row-for-row correspondence is one sufficient way to establish the histogram condition. The proof derives the lengths of the emitted chunks from the ordinary-writer and observed-event obligations. It proves equality of the profile total and pooled weight, and equality of the public score and actual hit mass for every proposed suffix. Waiting has score zero and misses the entire eligible mass.

Let **T** be the total weight of the group's eligible rows and **S** the weight matched by its committed suffix. That suffix maximizes **S** among permitted suffixes. The group's first public difference mass is **T − S** plus its weighted residual public differences. These residuals include differing feedback on matching transfers and arbitrary differences on unclassified events. Its private mass counts unequal addressed private replies on equal-public blocks. A block with both differences contributes to the public term once. These are numerator weights in the full experiment. [Group identities](header_public_groups.rs)

For any duplicate-free list of public keys, the verified arm budget advances by

```text
new budget = 2^bits_per_round × previous budget
           + public and private first differences on the listed keys
           + public and private first differences on the remaining active keys
```

A complete list of active keys makes the last term zero. A stopped or previously differing prefix acquires no new charge. Earlier mass keeps the multiplicity of its unused random suffix. The budget bounds the original arm's coupling loss, and its denominator after round **k + 1** is the total setup weight times **2** raised to **(k + 1) × bits_per_round**. Applying this recurrence at each round supplies the two arm costs for the existing application bound. A deployment still needs evidence for its sampler, public profiles, ordinary events, remaining public and private costs, and cryptographic advantage. [Application theorem](causal_round_loss.rs)

The checked two-command experiment stores its first raw block privately and publishes the same addressed response prefix. The construction proves equal keys for matching setups, distinguishes a setup that emits a different next signal, and stops another setup before the second command. Its executable finite instance exercises four hidden prefixes in one public group. Each individually matches the selected offer on zero or two of its two possible continuations. The public histogram uses four rows for eight hidden rows. It starts with a different label, splits one observed count, merges another, and includes a zero-weight unobserved chunk. All 231 permitted suffixes score identically on the two representations. The common offer matches **10 of 16** weighted continuations across the group. Its six header misses and one feedback difference give seven public differences. The group also contributes three private differences. A second public key contributes two differences of each kind, giving **9 public** and **5 private** among **28** weighted schedules, including eight stopped schedules. [Executable fixture](header_public_groups_vectors.rs) · [Verification evidence](header_public_groups_evidence.json)

Replay from the repository root with the pinned toolchain.

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_header_public_groups.py > /tmp/header-public-groups.json
cmp /tmp/header-public-groups.json proof/ideal-attestation/header_public_groups_evidence.json
```
