# Validation evidence

The JSON reports in this directory are historical observations of the sources,
models, tools and artifacts identified in each report. They are not a rolling
claim that every check passed on the latest working tree. Preserve their recorded
counts and hashes; a new run needs new evidence rather than rewritten history.

## Evidence families

| Evidence | Scope |
| --- | --- |
| `qwen3-*.json`, `tokenizer-reference.json`, `embedded-reference.json` | Original model/tokenizer/reference and host executable checks. See [the overview](../README.md). |
| `arithmetic-*.json`, `native-*.json` | Arithmetic proof, code-generation and integration snapshots. See [native arithmetic integration](../docs/native-arithmetic-integration.md). |
| `tokenizer-proof*.json` | Tokenizer proof and reference snapshots. See [tokenizer verification](../docs/tokenizer-verification.md). |
| `cache-view-performance.json` | A historical paired host performance observation, not an enclave benchmark. |
| `linux-aarch64/` | Native Linux inference, VM and ELF evidence at the recorded baseline, not a Nitro run. See [Linux validation](../docs/linux-validation.md). |
| [`tee/nitro/local-validation.json`](../tee/nitro/local-validation.json) | An earlier TEE implementation snapshot with its own hashes/counts; it predates the full composition/confidentiality extension. |

## Clean service baseline

Commit `2f5991e19da1c41bc39a18ac8993ed81e5080ec3` has a clean, unsigned local
check receipt. Its gate passed all 26 required groups, including 402 inference,
107 boundary and 9 concrete-producer proof obligations (518 total), proof
mutations, runtime checks and the real-model encrypted service test. Separate
Linux ARM64 and x86-64 musl release builds produced static service/relay binaries.
There was no hardware launch, signed production release or external audit.

On the development checkout, the receipt, hashed logs and cross-build metadata
are retained under `target/observable-confidentiality-evidence/`. These generated
files are ignored and are not distributed by Git. The receipt binds that clean
commit, not subsequent changes. In particular, the separate optional embedding
experiment, documentation cleanup and later assurance work are not covered by
that receipt.

The current required check list is executable in `tee/release/gate.py`; do not
use the historical group count above as a substitute for it. To produce a new
candidate, follow [release acceptance](../tee/RELEASE.md). A dirty-tree run is
development evidence only and cannot authorize production packaging.

## 2026-11-27 development snapshot

The later development gate passed all **40 required groups**, including 95 root
tests, 154 TEE tests and six optimized erasure checks. One real-model test was
ignored. Its unsigned receipt explicitly allowed dirty source, so it supplies
neither real-model acceptance for that run nor authorization to package a
production release. Documentation or code changes after its frozen inventory
are not covered by that receipt.

On the development host, `target/crypto-reuse-status/implementation-evidence.md`
indexes that gate and the separate implementation results: a complete pinned
ChaCha20-Poly1305 replay and full ARM64 X25519 correctness/safety replay pass;
SHA-2 stopped at its resource guard before any of twelve theorem comparisons.
The candidate adapter has 13 separate tests, and its checked buffer bridge has
four obligations with 17 rejected semantic mutations. Native primitive/wipe
contracts, allocation and compiled preservation remain premises. Production
cryptographic dependencies are unchanged.

The generated evidence directories are ignored and may be absent in a fresh
clone. Reproduction and exact scope are in
[cryptographic implementation reuse](../proof/crypto-reuse/README.md). The
recorded x86-64 crypto wrappers, ARM64 X25519 object and ARM64 service-leaf
certificate have separate architecture/artifact scopes; they do not compose
automatically into a certificate for one deployed application.

## Stronger-assurance components

The [assurance status](../assurance/README.md) records checked attestation paths,
production NK, concrete service composition and the exact computational/compiler
scope. Commands generate source-bound reports under `target/assurance/`,
`target/crypto-pilot/`, `target/noise/`, `target/noise-refinement/`,
`target/compiler-pilot/`, `target/service-machine/` and `target/native-wipe/`. The integrated gate
requires the applicable checks. The service-machine report covers selected
arithmetic leaves in its separate feature build and lists all uncovered code;
neither it nor the wrapper pilots prove the whole linked service. The separate
[native-wipe checker](../proof/native-wipe/README.md) certifies the default Linux
ARM64 service's selected cleanup helper and Noise adapter when its fresh replay
passes. Its receipt covers those routines, not every caller or destructor, and
does not add coverage to the historical receipts above.

## Remaining acceptance

Genuine attestation, exact EIF/bootstrap behavior, hardening and teardown, and
full-model enclave capacity require the [Nitro acceptance checks](../tee/nitro/LIFECYCLE.md#validation-and-acceptance).
Successful tests establish observed behavior for their setup; hardware/OS,
cryptographic and compilation guarantees still have the explicit scope in the
[confidentiality argument](../docs/observable-confidentiality.md).
