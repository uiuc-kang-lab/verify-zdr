# One honest challenge against a finite prior signing inventory

An environment runs one honest client approval and stops before submitting a private request. Its bit is one exactly when that client accepts. `fork_source::observe` calls the existing `setup::test_offer` and extracts the original signed report on acceptance. A refusal or an attempt stopped before the client returns contributes zero. The two-run comparison below is a reduction that estimates this single-attempt test. The environment itself needs only one attempt. [V1 experiment](../../assurance/security-experiment.md) · [Original signed-message extractor](../approval-statement-reuse/extraction.rs)

Save a simulator's pre-challenge state, including any correlated hidden setup needed to reproduce its continuations. Fix a finite inventory of at most **M** previously signed raw statements at that point. Two independent continuations from this *same* state sample honest challenges and run the ordinary candidate. The candidate can choose offers adaptively and need not know which inventory slots will be credited. A slot is selected by equality of the original signed message, so even an opaque archived statement with an unknown nonce opening can be credited. Duplicate inventory entries receive a single selected index. When both continuations approve the same archived message on different challenges, the reached `compare` supplies its two different 161-byte binding inputs to the original game port. Their source digests agree, even if the approved certificates or signature bytes differ. No archive is passed to this comparator. [Source observation and comparison](fork_source.rs)

Let **p** be the probability of such an inventory-covered approval in one attempt, **κ** an upper bound on the mass of any single credited nonce conditional on each pre-challenge state, and **η** an upper bound on the ordered-pair comparison mass. The formal result is

```text
p² ≤ M (κ p + η).
```

In particular, if the paired comparison mass is zero, p ≤ min(1, Mκ). For positive η, a claimed covered rate q with q² > M(κq + η) is impossible. Conditioned uniform independent challenges supply κ ≤ 2⁻²⁵⁶. Uniformity across averaged prefixes is insufficient. The bound counts two successful resumptions with the same *complete signed statement*. [Exact counting proof](fork_mass.rs)

A prefix h has integer weight wₕ. Each positive prefix's continuations have a common refined ticket denominator D, including rejected, absent and uncredited outcomes. For W = Σwₕ, the one-run denominator is WD and the fork denominator is WD². The weight of an ordered pair in a given prefix is wₕ times the two conditional ticket weights. Zero-weight prefixes need no defined conditional distribution. Finite rational conditional populations can be refined with the least common multiple of their positive totals; their prefix probabilities stay fixed. The checked source-level partition gives the total approval rate as p plus the measured probability of approvals outside that prefix's inventory. [Denominators and separation criterion](fork_population.rs)

### Signing-game connections

The single-run wrapper submits one signing-game Verify with the original raw public key, signed input and signature per approval. Native certificate-chain verification and the observer’s own work still count toward their separate budgets. For a successful non-inventory report, a matched accepting verification under an enrolled game key is either a chronological whole-run loss or has an actual earlier enrolled signing for that precise key and message. The latter signing is classified relative to the pre-challenge cut. A signature already present there was omitted from the inventory. A signing at or after the cut and before verification is legitimate online coverage. A missing or mismatched verification or key attribution costs a residual ticket. Later signings cannot pay for an earlier approval. [Origin and class theorem](fork_origin.rs)

The paired experiment uses one Compare on a reused original message with different accepted nonces. When the two reached hash values agree with the actual game implementation, that Compare witnesses the whole-run loss predicate. The ordered-pair budget covers whole-run loss plus an unmatched charged comparison, taking the union per pair. Every charged left ticket belongs to a single slot, so a loss row of the fork experiment is never multiplied by the number of archive slots. Distinct prefixes may retain different authenticated inventories. [Paired game budget](fork_game.rs)

`fork_origin::excludes_class` fixes one real law, one observer and one proposed epsilon. If *every* simulator in a stated class has a certificate with a small enough single-run origin budget and paired-game budget, the real acceptance rate exceeds each candidate's rate by more than epsilon. It compares integer probabilities by exact cross multiplication and permits the real law to have a different denominator. For W positive prefix units, cap c in D conditional units, H allowed one-run origin tickets, F allowed ordered-pair tickets, and integer threshold k, sufficient conditions are

```text
k² > W M (c k + F)
(H + k)/(WD) + epsilon ≤ real_yes / real_total.
```

This test can exclude a one-attempt simulation regime even when a single execution never exhausts all pre-issued slots. The earlier distinct-approval theorem uses multiple successful challenges on one increasing chronological history and requires a single game law. The fork result needs efficiently resumable conditional state or a justified equivalent two-continuation experiment, and a priced reduction on that complete unconditioned fork law. Single-run and fork laws have distinct resource budgets. A caller seeking to reuse a single numerical game bound for both must account for both reductions and their precise event convention. [Earlier threshold](../approval-game-marginals/README.md)

### Deployment obligations

V1 lists Start, Connect, Submit, Complete and Stop/Dispose. Connect assigns public transcript material to the simulator. Start publishes the approved deployment identity and permitted start observations. These signatures alone supply no inventory of legal signed statements, and do not decide whether some separately permitted public interaction yields a valid fresh signed document. Public challenge, offer bytes, issuer or attester outputs, deployment metadata, calls via an attacker-owned client and all legal setup inputs must be accounted on the same interface before claiming a bound for every allowed simulator. Reusing real device state across two forks needs evidence. V1 prohibits rollback or cloning of secret-bearing physical epochs. The mathematical reduction concerns two independently distributed software continuations, with a separately justified efficient common setup for both. A real acceptance lower bound under legal scheduling and entropy, the public I/O/clock correspondence, key enrollment, relevant verification and digest agreement, compile/native correspondence and reduction running times remain external. The checked result prices no production probability.

The independent examples enumerate 1,024 tiny finite tables, a zero-weight prefix, different conditional denominators, early stops and a regime with fresh online issuance outside the prior inventory. A uniformly distributed marginal nonce that is determined once the prefix is fixed yields zero differing-nonce pairs. Hypothetical opaque-statement labels exercise arithmetic only. The ordinary signed-tuple replay uses the repository's historical AWS document and verifies the original signed-input fingerprint against its frozen parent. It measures no deployment approval rate. [Examples](examples.py)

### Replay

From a complete repository checkout with the pinned Verus and Rust compiler:

```sh
python3 -B proof/single-challenge-fork/check.py --verus "$ZDR_VERUS" --rustc "$(rustup which rustc)" --check
```

Set TMPDIR to scratch space for the full checked source crate and the compiled historical extraction fixture.
