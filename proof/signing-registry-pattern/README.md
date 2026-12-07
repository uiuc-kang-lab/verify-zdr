# Comparing the signing alarm across different public keys

The client pins an AWS trust root. The CryptoVerif registry generates new signer keys. An observer who sees the actual keys can distinguish two traces just by reading the first enrollment. The signing alarm has a more specific test. After a successful verification it asks whether the same signer was enrolled and whether that signer previously signed the same raw input.

For every finite prefix, Verus proves that this alarm has the same value after recording the following information about each event.

| Event | Recorded fields |
| --- | --- |
| Enrollment | Position where this signer first appeared |
| Signing | First position of the signer, first position of the exact raw input, input length |
| Verification | The same two positions and input length, signature length and actual Boolean verification result |

Positions are the indices of first appearances in the ordered trace. They preserve key equality and input equality, including repeat signings, keys first seen at verification and repeated verification with a different signature. Even when the full trace is available to the proof, encoding a prefix gives exactly the prefix of its encoding. The `tables` theorem proves the correspondence for enrollment, signing history and the irreversible alarm at every cut. [Projection and prefix theorem](pattern.rs)

## Application bound

Let W and V be the total weights of the application and independent registry experiments. Let C be the weight of the first exceptional receipts and packets charged to causes other than the registry alarm, and G the weight of independent registry traces that raise the alarm. For each recorded pattern, compare its application weight times V with its game weight times W. Sum the positive excesses to obtain Δ. The source and game can use different types for keys, and an atom may occur in multiple weighted rows. For positive W and V the observer distinguishing probability is at most

```text
C/W + G/V + Δ/(W × V).
```

Both observer win counts and the exceptional mass satisfy the corresponding integer inequalities. The denominator-free results also hold for zero total weight. When both arms use one key representation, Δ is no greater than the discrepancy on the full raw registry traces. A two-trace example with different root keys gives full raw discrepancy one and projected discrepancy zero. Both symbolic traces in this example raise the alarm. Its verification answers are stipulated; it makes no cryptographic claim about AWS. For partial evidence, proved lower counts of complete source patterns earn only their overlap with the independent game law. [Adaptive bound, contraction and partial coverage](advantage.rs)

This projection applies to the registry term of the existing adaptive receipt proof. The application observer and the parties that choose subsequent calls still see their original public data, including pinned key material and signatures. Behavior that depends on those values can change the pattern frequencies and Δ. Counting sample traces as a deployment distribution, or replacing AWS's fixed root with an independently generated game key, requires separate justification. The physical issuer, finite resource bounds, faithful online calling policy, primitive assumptions and all other application charges retain their prior obligations. [CryptoVerif registry](../certified-signing-game/README.md) · [Original receipt observer](../receipt-owner-advantage/README.md)

## Replay

```sh
source scripts/env.sh
python3 -B proof/signing-registry-pattern/check.py > /tmp/signing-pattern.json
cmp /tmp/signing-pattern.json proof/signing-registry-pattern/evidence.json
```

The checker stages the frozen adaptive observer, adds the original finite-overlap and partition-refinement proofs, and runs strict Verus. Its six mutations check identity aliasing, input aliasing, the actual verifier answer, dependence on future repetitions, the law discrepancy and the partial coverage premise. [Replay checker](check.py)
