# Application bound from public setup captures and private initial seeds

The full two-arm application theorem derives the acquired endpoint population from the same public documents produced by the sequential setup and a weighted law of its private initializers. It reuses the represented setup comparison, both signed packet bounds, the finite query envelope and the original application cap. The caller no longer supplies a second histogram of final acquired scheduler or challenger states.

## Binding a finite population

`Source::acquire` returns the actual retained acquisition and its public document together. The source contract binds the private seed at entry and the complete public observation at exit to that occurrence. It also requires the original policy, issuer and public-label checks. The normalized observation consists of every public attempt, in order, the setup end reason, the suffix label and the handoff decision. `collect` acquires each input once. `collect_initializers` calls the existing concrete document collector on a vector of initializer ports, word stacks and issuers. Its private premise refers to the incoming port state and ordered words. Its public premise can be checked against the resulting documents.

`Evidence.priors` supplies exact unnormalized counts for the **joint** pair of public observation and private initial seed. An application must establish this law independently for its input population. Two laws can have the same public and private marginals while pairing every public value with a different seed. `crossed` verifies that counterexample. Reordering occurrences, splitting an occurrence’s weight, merging equal pairs and adding zero-weight rows all preserve the required histogram.

For each joint pair, the proof replays the scheduler commands from its fresh configuration and the addressed packet calls from the supplied private initializer. The capture theorem identifies the resulting row with the original retained object. The reconstructed endpoint includes the scheduler snapshot, challenger state and remaining ordered words for an open gate. A closed gate masks those protected fields under the scoped comparison and retains them under strict comparison. Optional compaction adds the weights of equal complete signatures. For example, the checked closed-gate case merges occurrences of weights 2, 3 and 0 into one row of weight 5. All private reconstruction and histograms live in proof state. The public document format stays the same.

When the suffix needs `n > 0` rounds, each positive open occurrence must start with enough words for its actual forwarded setup calls plus `n`. Both successful and silent forwarded calls consume a word. Locally refused commands consume none. `remaining_capacity` derives the suffix capacity on the reconstructed table, including after compaction. A zero-round suffix requires no additional words.

## Application and replay

`initial_seed_complete::complete` applies the earlier represented application theorem directly. It requires the measured device/reference endpoint laws, the common public decoding and gate, valid local transport certificates, the signed packet allowances and the existing round comparisons. For positive matched-open weight it includes each arm’s setup allowance once plus the covered packet allowance. It preserves the empty matched-open branch, the total masses, both acceptance inequalities, and both signed guess inequalities.

A deployment still needs evidence for the initial seed and complete public observation law, its measured endpoint law, the selected packet primitives and assignments, and the actual issuer and release. The theorem establishes the correspondence for typed captured values. Authentication of external files, the private initialization process, and finite-to-deployment extrapolation are separate steps.

```bash
source scripts/env.sh
python3 proof/ideal-attestation/check_initial_seed_application.py --verus "$ZDR_VERUS"
```

The checker rebuilds both pinned parent stages, verifies their combined crate and compares the generated public fixture with the earlier capture fixture. Its targeted mutations exercise private/public pairing, occurrence binding, scheduler and port replay, open residuals, word consumption, merged weights, measured endpoints and both signed directions.

A separate native exercise runs both new collectors on four finite occurrences and checks their complete public documents. Two open occurrences use different synthetic initial word sequences and produce identical public documents. The other two reach issuer denial and a silent forwarded Prologue. Eight executions run the original suffix on the object returned by the new derived draw in both vote orientations. The exercise also checks an empty batch.
