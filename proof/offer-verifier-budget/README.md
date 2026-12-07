# Verifier query counts and signed-input sizes

The certificate path can submit up to 16 certificate checks and one COSE check in an attestation attempt. The source projection proves this limit through the actual scalar guards and dispatch sites. For such traces, Verus proves that any interleaving of `T` started attempts makes at most **17 × T** verifier queries over at most **32,681 × T** signed-input bytes. An attempt can contribute zero checks, reject, or remain in flight when observation stops. The theorem counts all submitted checks, including a check whose result is false. [Budget theorem](budget.rs) · [Actual verifier queries](../offer-verifier-queries/README.md)

The largest single verifier query is bounded by **16,297 signed-input bytes**. Each accepted certificate profile contributes at most 1,024 bytes of `TBSCertificate`. For any envelope admitted by the production COSE decoder, its canonical signing input is at least 87 bytes shorter than the original evidence, which is capped at 16,384 bytes. This calculation accounts for nonminimal definite-length CBOR headers, the signature header and the original 96-byte signature. [COSE layout](../../tee/boundary/src/attestation_parser.rs) · [Signing input](../client-cose-signature/message.rs)

When the reduction submits exactly these verifier calls, the count bounds `Nverify` and the 16,297-byte limit bounds the verifier’s `raw0` input. The three registry reduction times retain their other arguments. Any additional direct queries to the same registry must be budgeted as well. Signing-oracle inputs chosen by other callers, the number of honest keys and issuances, key identity, machine execution costs and the actual number of started attempts have separate budgets. The volume counts the original messages supplied to the signature checks. Framing, key bytes, signatures and other hashing calls carry their own costs. [Registry game and resource definitions](../certified-signing-game/README.md)

From the repository root, replay the complete staged proof and its semantic controls with the pinned verifier.

```sh
source scripts/env.sh
python3 -B proof/offer-verifier-budget/check.py > /tmp/offer-verifier-budget.json
cmp /tmp/offer-verifier-budget.json proof/offer-verifier-budget/evidence.json
```
