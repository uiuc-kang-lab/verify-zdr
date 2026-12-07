# Stronger assurance: implemented components

The repository now contains a versioned [security experiment](security-experiment.md),
a machine-readable [trust inventory](tcb.json), checked production adapters
and executable cryptographic and machine-code proof components. These reduce specific software
assumptions; the full service still has conditional confidentiality guarantees.

For the remaining end-to-end obligations and their completion criteria, read
[Full application proof](APPLICATION-PROOF.md). The
[2026-11-27 evidence summary](evidence/crypto-reuse-2026-11-27.json) records the
completed local runs and their exact scope. It survives a fresh checkout;
the full generated logs remain local. Its historical source binding does not
automatically certify later documentation, commits or deployed artifacts.

| Work | Implemented and checked | What remains |
| --- | --- | --- |
| Claim and trust inventory | Explicit ideal-service/adversary/leakage interfaces; named premises, dispositions, source classifications, anchored component/effect relationships and selected dependency graphs. The validator rejects missing premises, unclassified files and broken anchors. | Complete machine-trace semantics, mechanically verified call/effect closure, final approved client/service artifact and target. The inventory is a reviewed ledger, not a whole-program effect analysis. |
| Attestation acceptance | Production COSE/document parsing, exact signing bytes, freshness, restricted DER/profile/path validation, measurement construction and fixed Nitro policy fields are checked together. The path checks pinned root, exact names, dates, constraints, key usage and original TBS signatures. | Native hash/P384/ECDSA arithmetic, output wrapper copies, profile suitability and current NSM deployment acceptance. This restricted validator does not implement general name normalization or revocation. |
| Stream adapter | Production exact-read/write loops over single-transfer primitives; exact successful transfers and prefix-only output on failure, including short calls and interruption. Nine checked obligations and 12 semantic mutation regressions. | Native syscall/error mapping, other crypto/device/lifecycle adapters and complete effect closure. No liveness claim. |
| Model loader and entropy | Production loader proves size bounds, exact private copy, EOF probe, digest acceptance and cleanup decisions; NSM entropy fill proves exact reply copying, wipe calls and permanent failure poisoning. 26 semantic mutation regressions and ten focused runtime tests. | Single native read/allocation/hash/device/wipe primitives, entropy quality and physical erasure. |
| Source service composition | The measured service calls a checked wrapper specialized to the actual model producer. Every encrypted response is linked to the same transport's authenticated receive-buffer prefix and one permitted model invocation, including failed-write prefixes. | Computational real/ideal composition, complete native effect closure and compiled preservation. This functional source theorem does not construct the cryptographic simulator. |
| Receipt reduction | Exact finite uniform-random-tape ciphertext-receipt reduction, checked executable simulator and query accounting, and a harness calling the actual request function. Eighteen new checked obligations and seven semantic mutation regressions. | Composing the active channel/service experiment, primitive refinement, entropy/forgery/collision accounting and the full real-to-ideal simulator. |
| Production NK implementation | Checked byte expressions and executable code for initialization, HMAC/HKDF, es/ee messages, transcript hashes, Split directions, handshake state transitions, low-order rejection and one-use AEAD directions. Packet encoding and X25519 clamping have checked round trips. Production directly uses this core. | Native RNG/X25519/SHA256/ChaChaPoly/wipe implementations, fixed-hash instantiation and the remaining typed-byte bridge to the computational model. |
| Opt-in ARM64 Noise backend | The linked SHA-256, 32-byte-key HMAC, reader and writer HKDF fragments, and complete transport split have value proofs. Split proves role-ordered output keys and clearing of the retired symmetric state. Dalek input proofs cover native scalar clamping and peer-coordinate decoding. [Candidate evidence](../experiments/static-sha256/README.md) | Prove the remaining native X25519 and AEAD paths and connect the surrounding handshake, application effects and measured release. |
| Crypto proof reuse | All four pinned Intrinsic ChaCha20-Poly1305 x86-64 theorem comparisons and both s2n-bignum ARM64 X25519 correctness/safety theorems passed local replay. The candidate AEAD buffer bridge has four checked source obligations and rejects 17 semantic mutations; 13 separate adapter tests exercise the production NK core with candidate primitives. | SHA-2 replay stopped at its 20 GiB resource guard before theorem comparison. Bind accepted proofs to one selected deployment architecture and the exact linked backend, preserve cleanup, finish P-384 coverage and compose the computational byte bridge. Production crypto dependencies are unchanged. |
| Computational Noise model | CryptoVerif proves left/right bit secrecy and two injective message correspondences for the one-key model and a no-compromise multi-context model with independent static keys, exact prologues and zero-DH rejection. Reports retain parameterized bounds and negative cases. | Native primitive and typed-X25519 correspondence, fixed SHA-256 instantiation, attestation composition and the complete service simulator/leakage theorem. NK does not authenticate client identity. |
| Compiled-code track | Eleven wrapper instances have separate SMT checks. The `machine-assurance` service profile preserves arithmetic call boundaries for checking actual Linux ARM64 service symbols; the worker establishes and checks FP controls before serving. See the machine report for exact byte coverage and proof status. | Most service code, native libraries, complete calls/memory/control flow, proof erasure, linking and whole-executable preservation. The default optimized service is a distinct build and has no implied symbol coverage. |
| Native cleanup | The separate [native-wipe checker](../proof/native-wipe/README.md) has accepted helper/Noise-adapter evidence for initialized-span zeroing, return/frame properties and modeled event safety. The conditional HMAC theorem proves both 64-byte pads zero and the saved registers and stack pointer restored from function entry through RET, given the two hash contracts. The Linux hash track covers resolver and adapter segments plus the concrete SHA256 reset method. | Production discharge of the hash domain, normal-return and frame contracts, and the composed access trace; other callers, wipes, destructors, spare capacity, copies and abnormal termination. The caller extension does not establish HMAC cryptographic correctness or physical erasure. |

The release logs record the integrated boundary obligation count for their
exact source snapshot. Counts describe coverage units, not a numerical security level. The receipt
pilot rechecks/imports that boundary; its imported obligations are not counted
as additional new proofs. The eleven wrapper queries per target use a separate
trusted instruction lifter and SMT model. The service machine track adds separate
Verus obligations for its decoder, execution model and exact selected code words;
its coverage ledger is essential to interpreting those results.

The parsers accept definite tagged or untagged COSE envelopes and definite
signed document fields, including non-minimal definite argument widths. A
complete nine-field signed document also accepts the break-terminated outer
map observed on Nitro. The signature covers that original encoding. The
archived ARM64 client selects the earlier definite-only parser. [Signed payload grammar](../tee/boundary/ATTESTATION-DOCUMENT.md#supported-signed-payload-profile)

## Reproduce the integrated software gate

The clean Linux x86-64 gate at `0d334039` passed all 49 required groups with the 1,192,099,840-byte approved model. The archive contains every command log, the canonical check receipt and eight component proof receipts. Its real-model group ran the exact encrypted integration test once. The example below permits local edits. [Check results](evidence/linux-software-gate-0d33403.json) · [Receipt and raw logs](evidence/linux-software-gate-0d33403.tar.gz) · [Earlier 48-group run](evidence/linux-software-gate-2b00cd5.json)

```sh
source scripts/env.sh
bash tee/check-security.sh --allow-dirty --model /absolute/path/validated-model.bf16
```

Install the additional proof tool explicitly once with
`python3 proof/noise/bootstrap.py`; see its [setup instructions](../proof/noise/README.md).
ARM64 cleanup replay also needs the pinned OCaml/HOL environment described in
the [native-wipe setup](../proof/native-wipe/README.md).
The checks themselves are offline. The gate requires the production parser,
stream, loader and entropy proof regression groups, the candidate crypto buffer
bridge regressions, RustCrypto and curve proof-reuse checker tests, the trust
inventory check, receipt reduction and computational Noise proof. On macOS ARM64 it additionally runs
the macOS and Linux ARM64 compiler pilots; Linux ARM64 runs the Linux pilot.
Both ARM64 hosts additionally check selected actual service arithmetic leaves,
inventory uncovered code, and require fresh native-wipe replay for the default
service's selected cleanup routines. Linux retains its NSM tests. These
results do **not** certify the full service or x86-64 code. The real-model argument is
optional for local checks and required for a production build. Required checks
are listed in [`required_checks`](../tee/release/gate.py).

Individual checks after sourcing `scripts/env.sh`:

```sh
python3 assurance/check.py --self-test
python3 tee/boundary/check-cbor-proofs.py
python3 tee/boundary/check-attestation-document-proofs.py
python3 tee/boundary/check-attestation-acceptance-proofs.py
python3 tee/boundary/check-stream-proofs.py
python3 tee/boundary/check-loader-entropy-proofs.py
python3 tee/boundary/check-crypto-bridge-proofs.py
python3 -m unittest discover -s proof/crypto-reuse -p 'test_*.py'
python3 proof/crypto-pilot/check.py
python3 proof/noise/check.py
python3 proof/noise-refinement/check.py
python3 proof/compiler-pilot/check.py  # native ARM64 target
python3 proof/compiler-pilot/check.py --target aarch64-unknown-linux-musl \
  --output target/compiler-linux-arm64-pilot
python3 proof/machine/check.py --check-default-build --output target/service-machine
python3 proof/native-wipe/check.py  # after native-wipe tool setup
```

Generated evidence is local and ignored by Git: `target/assurance/report.json`,
`target/crypto-pilot/check-receipt.json`, `target/noise/check-receipt.json`,
`target/compiler-pilot/report.json`, `target/service-machine/report.json`,
`target/native-wipe/receipt.json`, and
the chosen release-gate output directory. Each report states its scope. The
release receipt binds the larger source/tool/dependency snapshot and command
logs; an unsigned dirty development receipt cannot authorize a release.

## Next work

Complete SHA replay on a suitable proof host. In parallel, finish native
cryptographic and syscall/effect refinements, the computational Noise byte
bridge and composition across attestation contexts. Select one deployment
architecture before binding primitive certificates and proving the final
artifact: the accepted RustCrypto wrappers are x86-64, while the accepted
X25519 object and current service machine track are ARM64. Existing proofs do
not yet cover one complete linked deployment. Primitive integration and
artifact-level composition remain substantial separate projects.
No end-to-end numerical cryptographic bound, whole-program compiler proof,
constant-time result or universal physical-erasure guarantee is claimed.

See the [full assurance plan](../docs/formal-assurance-plan.md),
[upstream crypto proof reuse](../proof/crypto-reuse/README.md),
[candidate adapter](../proof/crypto-reuse/adapter/README.md),
[curve proof coverage](../proof/crypto-reuse/CURVES.md),
[envelope parser](../tee/boundary/ATTESTATION-PARSER.md),
[signed-document contract](../tee/boundary/ATTESTATION-DOCUMENT.md),
[restricted certificate and acceptance contract](../tee/boundary/ATTESTATION-ACCEPTANCE.md),
[stream contract](../tee/boundary/STREAM.md),
[loader and entropy contracts](../tee/boundary/ARTIFACT-ENTROPY.md),
[receipt pilot](../proof/crypto-pilot/README.md),
[computational Noise model](../proof/noise/README.md) and
[compiled arithmetic pilot](../proof/compiler-pilot/README.md).
