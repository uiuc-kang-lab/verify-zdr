# Charging only reachable bit-sensitive traffic in a worker hybrid

A focused worker can change a vote only after a phase-valid submit to that worker has a present operand whose original and alternate selections differ. A launch uses the same parked handshake state on both arms. A denied submit, an absent operand, a known public operand, or equal selected plaintexts gives the same machine event. The `coupled` theorem keeps the entire machine state equal up to the first qualifying submit, including any feedback-driven decisions. It proves that both arms agree on whether such a submit is reached before the fuel or observer stop. It does not require their histories to agree afterwards. [Coupling](sensitive.rs) · [Machine](../padded-interleaved-roster/machine.rs) · [Original selected operand](../padded-selected-send/selected.rs)

Fix the original real prefix rows and already-chosen ideal suffix channels for one worker in the hybrid. Let **H** be the original weighted mass of that worker’s rows that reach a bit-sensitive submit, **M** the worker’s row mass, **d** the primitive denominator and **C** the proposed worker cap. The stratum contributes at most **min(dH, MC)** to the scaled count. The first estimate follows from the joint run on each original row, including rows on which the final votes agree despite a sensitive submit. If dH ≤ MC, no cryptographic cap or operand legality for this stratum is needed. Otherwise the existing admissibility and numerical primitive fee must hold for the actual tester and its original adaptive operands. A stratum with no exposure on any positive row contributes exactly zero and can use a zero cap. In particular, a fresh roster stopped after at most one machine step admits zero worker caps and has zero total middle charge. Even an immediate submit is denied while the focused phase is waiting. [Weighted bound](sensitive.rs) · [Original primitive fee](../padded-two-starts/two.rs)

The proof sums these minima over the original independent row populations at each step of the roster hybrid. The resulting charge **Q** is at most roster mass times the sum of the supplied caps. The older globally qualified caps satisfy the new hypotheses. For positive roster mass **R**, the feedback-aware application bound becomes **Q/(dR) + EL/A + ER/B**, with both original exterior costs, arm normalizations, and the complete stopped votes preserved. Each minimum uses two independent bounds on the same unconditioned numerator. No reach frequency multiplies a conditional cryptographic advantage. Actual reach counts must cover the original supported prefix, focused row, and suffix cases of this tester. One observed deployment trace does not determine those masses. [Application theorem](sensitive.rs) · [Feedback-aware comparison](../padded-reached-feedback/README.md)

## Reproduce

Run in the qualified Rust and Verus environment.

```sh
python3.11 -B proof/padded-sensitive-worker-cost/check.py > /tmp/sensitive-worker.json
```

The checker recompiles the joined program and checks mutations to response eligibility, traversal past an insensitive action, a positive reached charge and the ideal exterior cost. [Checker](check.py) · [Receipt](evidence.json)
