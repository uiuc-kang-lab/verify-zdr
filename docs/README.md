# Documentation map

The repository implements a safe `no_std` inference library and a separate
attested Nitro service. Source-level proofs are conditional on named library,
cryptographic, compiler and platform assumptions. The service has local encrypted
inference evidence; actual Nitro image and lifecycle acceptance remain outstanding.

## Start here

| Question | Document |
| --- | --- |
| What works, and how do I run it? | [Repository overview](../README.md) |
| What privacy is in scope? | [Privacy scope and limitations](../LIMITATIONS.md) |
| Which inference bodies are proved? | [Proof scope](../PROOF.md) |
| What connects the current request to the response? | [Request contract](request-contract.md) and [service composition](service-composition.md) |
| What can the untrusted host observe? | [Conditional confidentiality](observable-confidentiality.md) |
| What stronger-assurance work is implemented? | [Assurance status](../assurance/README.md) |
| What remains for a full application proof? | [Application proof completion criteria](../assurance/APPLICATION-PROOF.md) |
| How do I qualify an operator-approved Nitro release and witness a session? | [Nitro handoff](../NITRO-HANDOFF.md) |
| Which crypto proof replays actually completed? | [Recorded 2026-11-27 evidence](../assurance/evidence/crypto-reuse-2026-11-27.json) |
| Which assumptions can be reduced next? | [Stronger formal assurance plan](formal-assurance-plan.md) |
| What was actually run? | [Validation evidence index](../validation/README.md) |

## Inference and integration

- [Request storage and isolation](../ISOLATION.md) and [scoped cache views](cache-views.md).
- [Greedy generation](generation.md), [tokenizer behavior](tokenizer.md), and
  [tokenizer verification](tokenizer-verification.md).
- [Native arithmetic integration](native-arithmetic-integration.md) and
  [compiler/hardware assumptions](compiler-hardware-bridge.md).
- [Embedded-model review](embedding-review.md) and [native Linux validation](linux-validation.md).
  The embedded-model executable is a host demonstration, separate from the Nitro
  service. Its historical measurements are not enclave capacity evidence.
- [Standard-library proof premises](../proof/stdlib/README.md),
  [native-float experiment](../experiments/native-float/README.md), and
  [RoPE table generator](../experiments/rope-generator/README.md).

The optional `oblivious-embeddings` feature is a separate library experiment
documented in [PROOF.md](../PROOF.md#oblivious-embedding-extension). It has a
limited modeled access-trace theorem; the Nitro service does not enable it and
does not claim whole-program side-channel protection.

## Service and release

- [TEE workspace](../tee/README.md), [boundary proof](../tee/boundary/PROOF.md),
  and [network effect contracts](../tee/boundary/EFFECTS.md).
- [Nitro build and client instructions](../tee/nitro/README.md),
  [attestation verifier review](../tee/nitro/ATTESTATION-REVIEW.md), and
  [lifecycle assumptions and hardware acceptance](../tee/nitro/LIFECYCLE.md).
- [Checked certificate/acceptance contract](../tee/boundary/ATTESTATION-ACCEPTANCE.md),
  [production NK refinement](../proof/noise-refinement/README.md),
  [computational Noise models](../proof/noise/README.md),
  [actual service arithmetic proofs](../proof/machine/README.md), and
  [selected native cleanup proofs](../proof/native-wipe/README.md).
- [Erasure inventory](../tee/ERASURE.md) and [signed release process](../tee/RELEASE.md).
- Internal review records: [request composition](service-composition-review.md)
  and [observable confidentiality](observable-confidentiality-review.md).
  These are internal source reviews, not external audits.

## Reading evidence correctly

Current contract documents describe the source/API scope. Historical reports
describe only their recorded inputs, source snapshots, toolchains and artifacts.
Generated receipts under `target/` are local outputs and are not included in a
fresh clone. A successful source proof does not prove its premises, a passing
reference test does not prove numerical correctness, and a cross-build does not
establish Nitro behavior. Keep these distinctions when adding a new result.
