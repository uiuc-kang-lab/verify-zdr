# Adaptive receipt ownership and the signing registry

The two Boolean win counts in the existing adaptive receipt experiment now have a bound with a single run-wide signing-registry term. The bound applies to every finite scheduler, poll budget, Boolean observer and table of nonnegative integer row weights. It preserves the source and public simulator’s separate histories. It replaces the earlier undifferentiated uncovered-leaf charge with a witnessed certificate delegation or another identified cause at the first actual discrepancy. [Adaptive bound](advantage.rs) · [Original experiment](../../tee/boundary/src/binding_experiment.rs)

## What is charged

For each positive-weight tape, the existing experiment stops its classification at the first packet mismatch or receipt without a unique owner. Zero-weight rows need no evidence. For an unauthorized receipt, the new proof calls `owner_from_approval` on the selected lane’s original returned approval, challenge, observed certificate/COSE queries, policy, offer bytes and verification clock. The epoch log must agree with the global audit at that approval’s decision. A repeated poll uses the first poll’s occurrence for its lane. The certificate chain is embedded in order and the root must already be enrolled by its first check. [Returned-approval theorem](../receipt-owner-signing/README.md) · [Verified approval origin](../client-approval-query-origin/README.md)

The first-hit weight goes to exactly one of the following causes, in order. Other incidents can coexist on the tape.

1. The original packet mismatch.
2. A binding or deployment hash collision at the selected receipt.
3. Reuse of the owning responder’s public key.
4. A prior signature on the report with no qualifying, already-provisioned epoch note.
5. A signed certificate delegating to a subject outside the monitored key set at its next check.
6. A successful verification on an enrolled key with no prior signature on those original bytes. The signing registry already has this flag by the approval decision and retains it on the full tape.

The sum of these disjoint charges equals the original first-hit mass. The first packet mass is unchanged. Replacing cause 6 with the mass of every tape whose registry ever raises the flag still bounds both directions of the observer gap. Each tape contributes its weight to that flag at most once, regardless of the number of attempts, polls or certificate links. [Classification and prefix proof](advantage.rs)

## Independent registry experiment

The proof projects each source tape onto enrollment, signing and verification events. A verification retains the normalized key, original message, signature and primitive answer. Replaying this projection gives the same monitored-key set, history and missing-input flag as the source registry. The projection omits epoch notes, private receipt information, lane choices and observer scores. An independently sampled registry law may have different support, duplicate traces, row weights or row order. [Projection and law comparison](registry_law.rs)

Let `W` be the total source weight, `V` the total independent registry weight, `C` the first-hit weight for causes 1–5, `G` the independent weight of registry traces that raise the flag, and `Δ` the sum of positive per-trace excesses of the scaled source projection over the independent law. The theorem proves

```text
|real wins − ideal wins| × V ≤ C × V + G × W + Δ
```

It also bounds the original experiment’s exceptional mass by the same right-hand side after scaling. With positive totals this gives an advantage at most `C/W + G/V + Δ/(W×V)`. It uses a full trace-law discrepancy, without assuming the observer conclusion or requiring a per-receipt failure probability. The checked weighted example gives one identical late-signed trace weights 2 and 3 in the source experiment. Its second copy contributes weight 3, and repeated checks within either copy add no extra weight.

The finite theorem takes the association between a reached lane and its registry positions as input. It checks the returned approval, the original queries and their order against those positions. Deployment evidence must additionally show that equal-looking calls from independently reached lanes occupy their own actual submission positions, and that the adversary obtains each result before scheduling later calls that rely on it. This is part of the online adapter requirement.

The independently checked CryptoVerif registry game bounds `G/V` when the external law comes from a legal online attacker using the specified cryptographic assumptions and query budgets. The finite theorem accepts any independent law and exposes the remaining discrepancy explicitly. Applying it to deployment requires a faithful, time-ordered enrollment, issuance, epoch and verification trace, the correct public-key identity projection, a legal computational adapter and a bound on its distribution discrepancy. The observer here is the adaptive receipt-write observer. Assigning this bound to a different whole-application observer requires its own reduction. [CryptoVerif game and bound](../certified-signing-game/README.md)

## Replay

```sh
source scripts/env.sh
python3 -B proof/receipt-owner-advantage/check.py > /tmp/receipt-owner-advantage.json
cmp /tmp/receipt-owner-advantage.json proof/receipt-owner-advantage/evidence.json
```

The checker rebuilds and strictly verifies the complete staged release-source crate. Five single-change controls target the epoch snapshot, the unit of registry accounting, the actual verification result, retention of a previous registry loss, and the independent distribution term. [Checker](check.py) · [Evidence](evidence.json)
