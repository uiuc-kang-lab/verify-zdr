# Software evidence and release acceptance

The release gate binds checks, actual source/dependency bytes, build settings and
artifact bytes in a machine-readable receipt. Its signature authenticates an
operator-authorized builder's observations. It does not prove that a compiler is
correct, that an EIF is reproducible, that an external auditor reviewed the code,
or that Nitro hardware meets the threat model.

`tee/check-security.sh` produces an **unsigned local candidate** by default.
Production packaging requires a signed build receipt verified against a public
key supplied independently by the operator. A key included next to downloaded
artifacts is never automatically trusted. This repository creates no production
signing key and contains no production private key.

## Rebuild the original service and replay its finite application theorem

Use the separate application checker with a clean, read-only proof checkout at
`dc395f6466badc323e59243ac4529c3c877eabc0`. That checkout needs the original
service revision in its Git history, the pinned Linux Rust and Verus tools, the
ARM64 musl target, the offline Cargo dependencies and Clang. The checker uses
Python 3.11 or later with the `cryptography` package. The output directory must
be new. Its parent must exist outside the proof checkout.

```sh
source "$PROOF_CHECKOUT/scripts/env.sh"
python3 -B tee/release/prepare_original_application.py \
  --proof-checkout "$PROOF_CHECKOUT" --verus "$ZDR_VERUS" \
  --client "$CLIENT" --model "$MODEL" --output "$OUTPUT"
```

The checker rebuilds the service from the archived source and patch, compares
the full service, client and model identities with the selected proof, and
replays the finite application theorem with its regression controls. A successful
run writes `result.json` after the replay receipt matches the published digest.
The build and verifier logs stay in the output directory on failure.

The resulting evidence applies to the selected software and the theorem's stated
population. Production qualification still requires the operator's signed release
and a witnessed session. A deployment-wide application bound also requires the
joint execution laws and a simulator with the capabilities specified in V1.
[Application proof obligations](../assurance/APPLICATION-PROOF.md#remaining-proof-obligations)

## Local checks

Run these commands in Bash from the repository root after installing the pinned
toolchain with `bash scripts/bootstrap.sh` and fetching the TEE dependencies with
`cargo fetch --manifest-path tee/Cargo.toml --locked` in that environment.
ARM64 hosts also need the pinned OCaml/HOL environment from the
[native-wipe setup](../proof/native-wipe/README.md) for the required cleanup replay.

```sh
source scripts/env.sh
bash tee/check-security.sh --allow-dirty
```

The `--allow-dirty` switch is explicit because this command is useful during
development. Such a receipt can never authorize production packaging. Omit the
switch for a clean committed tree. To also run real-model encrypted inference:

```sh
bash tee/check-security.sh --allow-dirty --model /absolute/path/weights.bf16
```

For the final clean, unsigned candidate, commit the completed sources and run
`bash tee/check-security.sh --model /absolute/path/weights.bf16` without
`--allow-dirty` or signing arguments. The same gate checks the model's fixed
validated digest through the encrypted integration test.

Outputs go under `target/tee-release/`: canonical `check-receipt.json`, individual
command logs and a fresh Cargo build directory. Failed checks return nonzero and
remove the previous receipt before starting. No enclave is launched.
The `application-release-tests` group exercises proof-profile selection, signed
packaging and the trusted-client observation checks with development fixtures.
The model test uses an exact name and must report one executed, passing test;
a successful Cargo exit with zero selected tests is rejected.

The gate also runs eight application proof checkers on the current source. They
cover the public Noise packet game, attested receipts, adaptive receipt
observations, signed report origin, the signing and digest monitor, the online
oracle, entropy sampling and monitored responder-key collisions. For each checker the gate archives its JSON receipt
beside its log and records the receipt digest. The individual proof logs and
model outputs remain in a directory for that checker inside the release logs. It checks that the full boundary
verification succeeded and matches the recorded proof inputs against its own
source and tool inventory. The component receipts retain their computational
bounds and assumptions. Each checker must produce a fresh receipt during the
gate run.

The required suite includes the root proof and root proof-regression scripts,
the boundary proof and its mutations (including observer, client/freshness,
lifecycle, network-effects, attestation-envelope/document/certificate/acceptance,
stream-adapter, model-loader/entropy and AEAD-buffer-bridge groups), the concrete
producer proof importing freshly verified inference and boundary contracts and
its mutation regressions,
root and TEE Rust tests with all features,
optimized crypto erasure/vector regressions, packaging and release regression
tests, the source-linked assurance inventory, receipt reduction, computational
Noise models and production byte-refinement proof, the RustCrypto and curve
proof-reuse checkers' regression tests, and
the vendored NSM tests on Linux. macOS ARM64 additionally runs the compiled
arithmetic pilot on eleven host wrapper instances and separately validates
eleven Linux ARM64 wrapper instances. Linux ARM64 hosts run the latter check.
ARM64 hosts also check retained arithmetic leaves of the actual service's
`machine-assurance` profile, with an explicit ledger of uncovered code. The
default optimized service is separately built and has no implied arithmetic
leaf coverage. ARM64 hosts also require the separate
[native-wipe checker](../proof/native-wipe/README.md), which certifies the default
service's selected cleanup helper and Noise adapter when its fresh replay passes.
The separate `--hmac-entry-contract` replay proves both 64-byte pads zero on
return under native hash domain, return and frame premises. The default
native-wipe gate also requires the cleanup access trace, which remains open.
Other callers, destructor cleanup, the hash implementation and physical
erasure have separate obligations.
None of these checks certifies the whole Nitro executable; see the
[assurance status](../assurance/README.md).
The machine-readable receipt lists each exact command, successful exit status
and log hash. Real-model inference is optional for local checks and required for
a production build. Hardware checks remain separate and are not labeled passed.

The later local run recorded on 2026-11-27 passed 40 required check groups on
macOS ARM64 and 731 application proof obligations (419 root, 302 boundary,
10 producer). It used a dirty source snapshot at HEAD
`2f5991e19da1c41bc39a18ac8993ed81e5080ec3`; its source-inventory hash is
`6956c51b91202de240efa1de40ed464f91f3f1efbc1979584df82a360794b239`.
The receipt and 617-file evidence package are retained locally under
`target/tee-release-crypto-reuse-final-20261127/`. This run did **not** execute
the real-model test and cannot authorize production packaging. See the
[durable historical summary](../assurance/evidence/crypto-reuse-2026-11-27.json)
for the separately completed upstream replays and their exact scope. The 13
candidate-adapter tests are separate supplemental evidence; checker regression
tests in the 40-group gate do not themselves replay upstream theorems.

A Linux x86-64 release test from commit `52d455f` ran the pinned Qwen3-0.6B
weights through a complete encrypted client/service session. The checked
response to “What is 2 + 2?” was `2 + 2 = 4.`. A second encrypted session
cancelled inference and returned an empty body. The test used the real Snow
transport over a Unix socket pair and the in-process attestation authority.
The receipt identifies the test executable, model checkpoint, packed weights,
tokenizer and successful test output. [Linux model evidence](../assurance/evidence/encrypted-model-linux-2026-11-28.json)

An earlier recorded candidate for commit `2f5991e19da1c41bc39a18ac8993ed81e5080ec3`
passed 518 application proof obligations (402 root, 107 boundary, 9 producer)
and 26 check groups on macOS ARM64, including the encrypted real-model test.
Its receipt and logs were retained locally under
`target/observable-confidentiality-evidence/`; that ignored directory is not
distributed by Git. The receipt is evidence for its recorded source hashes,
not for later edits or a deployed enclave. Neither historical run accepts the
current checkout merely because its HEAD matches; new source bytes, including
documentation changes, require a new receipt.
Linux adds the NSM test group, so the required count is platform-dependent;
[`required_checks`](release/gate.py) is authoritative. Separately recorded static
Linux ARM64/x86-64 builds are build evidence, not Nitro acceptance.

## Production build and package

First provision a signing key and distribute its public key through the
operator's existing trusted process. Keep the private key outside the source
checkout and distributable artifact directory. This gate uses the OpenSSL
`dgst -sha256` signature interface; use a compatible signing key under your
organization's key policy. Key rotation and revocation are operator procedures.

On a trusted native Linux build host of the target architecture, with the pinned
workspace toolchain, Docker and Nitro CLI available:

```sh
bash tee/nitro/deploy/build.sh \
  /absolute/path/weights.bf16 \
  /trusted/signing-private.pem \
  /trusted/pinned-signing-public.pem \
  /trusted/bin/nitro-client
```

The command refuses dirty sources, runs the full suite including encrypted
real-model inference, builds static service/relay binaries in a fresh Cargo
target directory, and signs `target/nitro/build-receipt.json`. It then validates
that receipt before copying anything into the image. The copied service and
relay must match the signed binary hashes; the model must match both the fixed
validated model hash and the exact file used by the integration test.

The existing deployment manifest remains version 1. Evidence is a sidecar,
`release-receipt.json` plus `release-receipt.json.sig`. After EIF construction,
the final receipt binds the exact EIF, PCR measurement output, client policy,
manifest, copied binary/model, Dockerfile, license and relay. The gate checks that
the policy's PCRs equal the measurement output, rejects zero/debug values, and
that its deployment manifest names the checked binary/model/tokenizer. The
copied Dockerfile and license must match the approved source snapshot. No receipt claims
that a locally generated PCR list is genuine hardware attestation.

Before signing, the gate runs
[`nitro-cli describe-eif --eif-path service.eif`](https://docs.aws.amazon.com/enclaves/latest/user/cmd-nitro-describe-eif.html)
to derive measurements from the actual local EIF. It requires a valid CRC and,
if the EIF is signed, a passing EIF signature check. The derived PCR0/1/2 must
match the packaged measurements and policy. The signed sidecar includes this
inspection and the exact inspected file hash; a file changed during inspection
or final validation is rejected. This uses the recorded Nitro CLI as a trusted
local parser and measurement implementation; it does not establish that Docker
and Nitro CLI faithfully compiled the approved inputs into the EIF or replace
hardware acceptance.

Validate an artifact directory without trusting a bundled key:

```sh
python3 tee/release/gate.py validate-release \
  --directory target/nitro \
  --verification-key /trusted/pinned-signing-public.pem
```

To approve a specific client together with an enclave, pass the reviewed
client executable as the fourth argument to `tee/nitro/deploy/build.sh`.
Finalization signs its SHA-256 digest and byte length in the same receipt
as the EIF, measurements, model and client policy. The client can be
distributed separately. Before using that pair, verify the file on the client
host with the operator's independently pinned public key:

```sh
python3 tee/release/gate.py validate-release \
  --directory target/nitro \
  --verification-key /trusted/pinned-signing-public.pem \
  --trusted-client /trusted/bin/nitro-client
```

Paired receipts require the client file for validation. Supplying a client
also requires its binding to be present in the signed receipt. The operator
selects the client after reviewing its build evidence.

This validates the signed historical build observations and exact artifact
bytes, including the signed EIF inspection relationship. Offline acceptance
does not execute Nitro CLI. It deliberately does not require the consumer to recreate the builder's
compiler installation. To additionally reject stale source/dependencies/tools
on the original build checkout:

```sh
python3 tee/release/gate.py validate-build \
  --receipt target/nitro/build-receipt.json \
  --verification-key /trusted/pinned-signing-public.pem \
  --service target/nitro/bin/nitro-service \
  --relay target/nitro/bin/nitro-relay
```

Production policy distribution must require the final signed receipt and the
operator-pinned key. The Nitro client still consumes its version-1 policy; the
release gate does not silently turn an unauthenticated policy file into trusted
client configuration. The launcher and runtime attestation checks are separate.

### Match the signed release to the ARM64 application proofs

Once the operator provides the paired release, its independently pinned verification key and the trusted client executable, select the service profile that was approved. Run the following from the reviewed verifier checkout. Use `--service-profile framed` for the second recorded service ELF.

```sh
python3 tee/release/validate_application_release.py \
  --directory /trusted/release \
  --verification-key /trusted/pinned-signing-public.pem \
  --trusted-client /trusted/bin/nitro-client \
  --service-profile original
```

When the operator distributes a SHA-256 fingerprint through an independently authenticated channel, add `--expected-release-signer-spki-sha256 "$APPROVED_RELEASE_SPKI_SHA256"`. The verifier compares it to the OpenSSL DER SubjectPublicKeyInfo for the same public key that verifies the receipt. The strict report identifies that key in `release_signer_spki_der_sha256`. With `--verify-eif-bootstrap`, its `offline_qualification_sha256` is the digest accepted by witnessed capture and replay for that package and proof checkout. The operator establishes which signer is authorized and whether the policy is current. [Witnessed session](release/WITNESSED-SESSION.md)

The command runs the existing offline release-signature, artifact, EIF inspection and PCR policy checks. It then matches the full service ELF, the co-signed client, the 1,192,099,840-byte Qwen3-0.6B weights and the tokenizer to pinned proof evidence. It checks the ten tokenizer table records in the signed build, the native version-1 deployment manifest and the strict client policy. The JSON result identifies the signed receipt, EIF, PCRs, policy, payloads and supporting evidence. The key and release directory are supplied by the operator.

| Service selection | Full ARM64 Linux/musl executable SHA-256 | Evidence specific to this selection |
| --- | --- | --- |
| `original` | `dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d` | Reference service for the constructor and honest-peer agreement proofs. Its recorded response headers supplied the calibration data. |
| `framed` | `d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded` | Held-out service for the header replay. A build from the later clean software-gate revision reproduces its loaded bytes and full stripped executable. |

The release report's `service_constructor_return` field identifies the successful responder constructor proof for each profile. For `original` it names the direct HOL Light theorem. For `framed` it also names the theorem that preserves the constructor entry predicate across the changed image bytes and carries its return to the caller. The latter requires the private scalar, binding and four receiver fields to lie outside the identified replacements. The original honest-peer agreement receipt retains its own artifact scope. [Constructor return across service profiles](../proof/service-handshake-profile-transfer/README.md)

For an existing deployment, choose the row whose digest matches the service in the operator-signed release. For a first qualification, the lab can approve either candidate. Their executable instruction segments match. Six bytes in three panic-location records differ in the stripped images, so their binary identities remain distinct. A third service or client build requires its own artifact binding and a replay of the affected native proofs. [Service comparison and clean build](../experiments/static-sha256/README.md#rebuild-the-service-proof-executable-from-another-revision)

Both selections use client `4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38`. The recorded unmodified service build produced `418b14284285edc0006372fb16e09e070a164375887c4f0446791c6bb75d1fd5`. The two selected images use the experimental static-SHA build. A normal or stripped build with different bytes needs its own proof binding. [Service build and framing profiles](../experiments/static-sha256/README.md)

The `conditional_application_evidence` section binds the enrolled-callback, committed-header and round-bound receipts to their shared prerequisites, the selected model and the two archived native session reports. The original service supplied the calibration headers. The framed service supplied the held-out observations. The report compares the five ordinary callback source inputs with the signed build inventory and lists matching, absent and differing hashes. A source match covers the listed bytes. Qualifying the staged pre-encoding gate on a deployed execution requires separate evidence, as does assigning a probability to the header mismatch. [Callback proof](../proof/ideal-attestation/enrolled_callback.md) · [Committed header replay](../proof/ideal-attestation/committed_header_writes.md) · [Round bound](../proof/ideal-attestation/header_round_loss.md)

The `public_group_budget` result links the selected round proof to its extension for a common header choice across equal public histories, signals and commands. This extension permits calibration from the aggregate weight of each accepted byte string. The release report identifies the theorem and leaves `deployment_law_verified` false. The operator still needs the actual weights and the probabilities of other public and private differences. [Public-group theorem and finite example](../proof/ideal-attestation/header_public_groups.md)

The selector also reconstructs `partial_header_coverage` from the archived public chunks. It compares the original and framed services with one ticket per schedule. The report gives a total variation bound for the first accepted chunk and for the complete header, first using only the held-out honest schedule and then both held-out schedules. Reusing the calculation for deployment requires a certified lower count for each included byte string and a justified total for that public context. [Coverage theorem](../proof/ideal-attestation/header_overlap.md)

The `robust_header_budget` field converts these finite calibration errors into upper counts for missed header predictions. Accounting for just the honest schedule gives upper counts of one for the first transfer and two for the complete header. Accounting for both schedules gives zero and one respectively, matching the observed misses. Actual deployed schedules still need their own total, known ticket weights and ordinary writer correspondence. [Calibration error in the application bound](../proof/ideal-attestation/header_robust_calibration.md)

The `addressed_callback` result identifies the model proof for two readers of one worker’s public poll decisions. It binds the earlier poll replay to its actual framed service and selected model for either release profile. Its `poll_replay_uses_selected_service` field says whether that replay used the service under review. Applying the result on a live release requires correct registration, timely availability of the observations and the checked gate for missing decisions. [Addressed callback proof](../proof/ideal-attestation/addressed_callback.md)

The `private_callback_budget` field joins that proof to the finite application experiment. A round with equal public observations can incur a private difference when only one side releases its addressed record. The bound keeps other private deliveries in order and assigns a separate cost when the qualified records differ. The signed release identifies the model and proofs. Quantifying those costs still requires the coupled deployment schedule. [Private delivery bound](../proof/ideal-attestation/callback_private_loss.md)

The `joint_application_budget` field identifies the two-arm theorem that uses both the public-header and private-callback results on one execution law per arm. It names both prerequisite receipts and leaves `deployment_bound_verified` false. A numerical security claim needs the two deployment discrepancy bounds, agreement with the sampled laws and the cryptographic game bound. [Combined theorem and assumptions](../proof/ideal-attestation/joint_header_callback_bound.md)

The `measured_application_budget` field links the protected device evaluator to the application observer. It charges a mismatch in the retained responder even when the public attestation bytes match. Only matching, publicly accepted handoffs enter the application theorem. The selected image still needs evidence for its device and scheduling laws. [Measured prefix and private replies](../proof/ideal-attestation/measured_application.md)

The `packet_reduction` field identifies the adaptive driver that connects application observations to the packet expression. A forwarded call consumes its challenger input even when the reply is silent. A refused command consumes none. The selector checks the packet game, all ten resource coordinates and the exact arithmetic theorem used by the driver. [Packet driver and resource accounting](../proof/ideal-attestation/middle_packet_reduction.md)

The `conditioned_packet_application` result uses the selected challenger's hidden-state distribution among sessions that survived the comparison and reached the same public handoff history. The release selector verifies the compiled measured and packet modules. Applying the theorem requires a valid conditional challenger for each reached group with positive weight. [Conditional packet bound for the complete application](../proof/ideal-attestation/conditioned_packet_application.md)

The `unconditioned_packet_application` result applies when one feasible packet program realizes the joint public and protected setup law of all deployed prefixes in both arms. This route charges at most one additional prefix mismatch mass when transferring the full-game bound to the surviving sessions. It requires a bootstrap and complete resource accounting compatible with the selected CryptoVerif process. [Full-prefix packet bound](../proof/ideal-attestation/unconditioned_packet_application.md)

The `packet_bootstrap` field identifies the structural proof on the selected packet process. After the caller supplies the challenge and offer, the registered key and prologue are used by both Noise roles. The receipt is tied to the same initiator attempt. The framed outputs and the responder's public-key equality hold exactly in the game. [Context origin queries](../proof/noise-packets/packet_context_origin.md)

The `packet_game_bound` field identifies the checked CryptoVerif game and its signed secrecy expression. The exact-rational calculator accepts resource limits, explicit primitive upper bounds and a lower bound on hash-output cardinality. Applying its result also requires the actual feasible packet driver and the correct finite experiment weight. The release selector supplies no numerical primitive assumption. [Packet calculation and input format](../proof/noise-packets/packet_advantage_bound.md)

The `packet_bootstrap.public_setup` result binds the exact key returned by a packet context to the authorization request, offer and Noise prologue produced by the executable bootstrap. The caller can start a new context on the same port after the initial game start. A genuine issuer still needs to authorize that context under the approved measured deployment. [Public setup proof](../proof/ideal-attestation/public_context_bootstrap.md)

The `packet_bootstrap.typed_setup_replies` result verifies that a public observer can recover a framed Ready challenge and offer, in order, from the bytes returned by the typed challenger. It binds the replies to the same scheduler, context and remaining challenger state. [Typed packet replies](../proof/ideal-attestation/typed_setup_reply.md)

The `packet_bootstrap.setup_population_coupling` result transports the finite population of actual setup executions to each measured arm. Uniform public decisions may lead to different observations. The theorem carries explicit costs for a public mismatch and for the remaining disagreement when the handoff survives. [Application bound with local transition evidence](../proof/ideal-attestation/setup_population.md)

The finite application evaluator checks a supplied joint prefix kernel, replays a setup certificate for each positive matched arm and combines the results with the signed packet expression and per-round losses. Its input includes the terminal-state extraction for each measured arm. Production weights, schedules and estimates require qualification for the selected release. [Application replay and inputs](../proof/ideal-attestation/measured_application_replay.md) The selected represented-setup theorem permits splitting and merging equal records under the full observable signature for the chosen strict or scoped comparison. [Exported row requirements](../proof/ideal-attestation/represented_setup.md) The recorded acquisition checker compares full weighted public records from each arm, including the original request, end reason and gate. [Acquisition recording and replay](../proof/ideal-attestation/measured_application_replay.md#check-public-acquisition-records) The policy-mixture theorem combines different fixed-policy experiments under a common pre-interaction seed distribution. [Policy probabilities and normalization](../proof/ideal-attestation/policy_mixture.md)

The stopping observer’s runtime calculation charges each reached prefix scan, including the initial empty scan, before checking the signed packet time budget. A deployment must supply operation prices and bound the rest of the adversary and environment in the same units. [Public observer costs and runtime](../proof/ideal-attestation/stop_observer_cost.md)

The [one-pass observer](../proof/ideal-attestation/incremental_stop.md) preserves the same public stopping decision and inspects each observed token once. Its [whole-run budget](../proof/ideal-attestation/incremental_observer_budget.md) prices repeated invocations against the full sequential game, including calls that stop on the empty prefix.

The lower-count replay checks optional weighted populations and distinguishes a terminal stop from an unfinished archive. Its fixed-input native monitor example leaves one of three tickets uncovered. [Archived inputs and numerical replay](../proof/ideal-attestation/censored_native_replay.md)

A verified observer can stop after any recorded public I/O event, including after a partial frame write. The honest QEMU relay archive exposes 156 returned reads and writes on each of the two CPU configurations. Lifting the result to a live relay requires its executions to realize the same prefixes. [Public stopping rules](../proof/ideal-attestation/stopped_public_observer.md)

The application bound now accepts lower counts for disjoint terminal observations when some executions stop partway through setup or a suffix. A prefix from a running execution earns zero agreement credit. A genuine stop can earn credit when both arms share its entire observed record and a common observer. [Terminal and unfinished records](../proof/ideal-attestation/censored_application.md)

For an ordered offer transfer, the verified cursor history identifies the exact prefix available at each sender, relay and client cut. The historical paired run exercises the document boundary on both selected service images. [Partial offer observations](../proof/offer-wire/offer_prefix_observation.md)

The concrete per-attempt and stop-summary observers can share a suffix execution when their weighted endpoint laws correspond. The checker reuses the acquired packet session and verifies the gate, each suffix draw and the terminal result. [Concrete observer correspondence](../proof/ideal-attestation/attempt_observer_bridge.md)

The finite acquisition format publishes one decodable event for each completed attempt. Its public handoff decision uses the known attempt limit and the observed results. [Per-attempt evidence](../proof/ideal-attestation/measured_application_replay.md#replay-one-event-per-completed-attempt)

For two qualified public endpoint marginals, the closed-history calculation bounds the entire application while allowing arbitrary behavior after handoff. Its replay can also take the tighter bound from a complete packet-and-setup case. [Closed-history inputs and replay](../proof/ideal-attestation/measured_application_replay.md#bound-the-application-from-closed-public-histories)

A release can bind the acquired setup evidence to a private joint law of initial challenger state, words and their public acquisition records. The verifier reconstructs the retained state and remaining suffix capacity on the same executions. [Initial-seed application proof](../proof/ideal-attestation/initial_seed_application.md)

Projecting a per-attempt observer onto a terminal summary requires correspondence of the underlying executions, policy decisions and suffix observations. The release must identify when each observer can see the setup data. [Observer projection](../proof/ideal-attestation/public_observer_projection.md)

The `packet_bootstrap.sequential_query_budget` result supplies the signed query ceilings and the whole-program command and submission bounds from the actual setup and suffix horizons. Its calculator checks the same domain for probability and runtime inputs. [Finite program budget](../proof/ideal-attestation/sequential_query_budget.md) · [Sequential calculator](../proof/noise-packets/sequential_packet_calculator.md)

The `packet_bootstrap.sequential_application` result carries a bounded sequence of public setup attempts through to the application's final observation. The real and ideal arms share the policy and observer, including how to decide on a closed prefix. Each arm retains its own entire challenger state. [Conditional application theorem for several contexts](../proof/ideal-attestation/sequential_packet_application.md)

The `packet_bootstrap.multi_context_setup` result verifies a bounded sequence of contexts on the same packet challenger. The public policy sees each attempt before choosing whether to continue. An early stop preserves the exact public queue and remaining challenger state. [Sequential context setup](../proof/ideal-attestation/multi_context_setup.md)

The `packet_bootstrap.reached_application` result gives the complete conditional application bound for an initial public setup followed by traffic on its actual scheduler. The real and ideal comparisons can have different reached states. Both use the same observer, and closed handoffs keep the prefix verdict. [Complete reached-state application bound](../proof/ideal-attestation/reached_packet_application.md)

The `packet_bootstrap.trusted_challenge_exposure` result prices an earlier owner's challenge when it was visible before a linked fresh draw by the selected trusted client. Each distinct earlier challenge contributes once. Caller-selected challenges and registrations after the draw remain explicit. [Trusted client challenge exposure](../proof/ideal-attestation/client_challenge_exposure.md)

The `packet_bootstrap.client_approval_origin` field connects the issued tuple to the trusted client's approval of the separately received offer. The selected report checks the joint signature bound and all its time definitions against the archived CryptoVerif result. The proof tracks a prior owner for a repeated challenge and specific signing, hash and provisioning exceptions. [Approval and issuer origin](../proof/ideal-attestation/issuer_offer_origin.md)

The `packet_bootstrap.retained_scheduler` field identifies the driver that resumes the same packet context after setup. It preserves earlier feedback, the pending protocol operations and the challenger's remaining random words. The checker replays the new calls from the actual retained state and verifies their combined resource counts. [Resumed packet driver](../proof/ideal-attestation/retained_packet_driver.md)

The `packet_bootstrap.independent_key_match` result bounds the probability of an independent native responder draw matching a key already announced by the packet context. Its fixed-base native proof selects the original service. The framed profile reports that original artifact as its reference. The estimate assumes fresh conditional uniform draws. [Independent key comparison](../proof/ideal-attestation/independent_offer_key.md)

The `packet_game_bound.runtime_envelope` result bounds all 35 runtime aliases in the selected CryptoVerif packet expression from explicit operation-cost intervals. Its signed coefficients use the appropriate lower endpoint when a coefficient remains negative. The adversary's total runtime requires a separate estimate. [Alias proof and calculator](../proof/noise-packets/packet_runtime_envelope.md)

The `packet_game_bound.hash_output_carrier` result interprets the game's hash-output type as all 32-byte strings. Its contribution to the secrecy expression is twice the initiator configuration count divided by 2²⁵⁶. Five primitive estimates and their deployment hypotheses remain open. [Carrier proof and calculator template](../proof/noise-packets/packet_hash_carrier.md)

The `packet_game_bound.exponent_collisions` result gives the exact fixed-point and independent-pair collision probabilities for the selected X25519 exponent sampler. Both are 2⁻²⁵¹ for a uniform draw over the clamped exponent interval. The release-specific RNG and scheduling evidence is still required. [Scalar collision terms and calculator inputs](../proof/noise-packets/packet_exponent_law.md)

Add `--verify-eif-bytes` to independently recompute PCR0, PCR1 and PCR2 from the signed ARM64 v4 `service.eif`. The verifier streams the image, checks the section table, CRC and signed file digest, and compares all three measurements to the approved policy. PCR0 covers the kernel, command line and ramdisks in file order. PCR1 covers the kernel, command line and first ramdisk. PCR2 covers subsequent ramdisks. The result appears in `eif_byte_measurements`. Image-signature verification and PCR8 still rely on the signed builder inspection where applicable. [AWS image reader and measurement rules](https://github.com/aws/aws-nitro-enclaves-image-format/tree/6a5fdad1adb981769da31c51377fb82efbb27d97/src)

The report’s `eif_measurement_stream` field identifies the verified section reader. Its theorem covers how every accepted partition of image reads contributes to the file digest, CRC and PCR0–2. The `eif_byte_measurements` field appears when validation actually checks those measurements on the supplied EIF. [Measurement proof](../proof/eif-measurement-stream/README.md)

Pass `--verify-eif-bootstrap` to additionally require the kernel, measured command line, `/init` and `nsm.ko` from the qualified ARM64 Nitro CLI revision. This option includes the customer-payload and PCR checks. The report records the four matched contents under `eif_byte_measurements.bootstrap_components`. The published reference is always available under `eif_bootstrap_profile`. Match the signed release digest with the independently verified session archive to use both results for one release. [Bootstrap identity](../proof/eif-bootstrap-identity/README.md)

On a successful `--verify-eif-bootstrap` run, `measured_bootstrap_supervision` binds the observed init, command and signed service to the native PID1 proof. The reference PID1 requests Linux restart when it reaps the service child. Resolving that request into a Nitro epoch transition requires platform evidence.

For a release packaged with the selected scratch image, `--verify-eif-payloads` includes the PCR check and also checks the files inside the measured customer ramdisk. It compares the size and SHA-256 of `rootfs/service`, `rootfs/model.bf16`, `rootfs/deployment.json` and `rootfs/MODEL-LICENSE` with their signed sidecars. It checks the service's owner execute bit and the exact command `/service` followed by a newline. The report includes the size and hash of the `env` file for operator review. The approved environment, boot code, mount behavior and execution on hardware are separate deployment inputs. [Nitro CLI ramdisk layout](https://github.com/aws/aws-nitro-enclaves-cli/blob/536dca352e130e23bb39b6227753c91ad702048d/enclave_build/src/ramfs_config.rs) · [Service image](nitro/deploy/Dockerfile)

This option accepts two uncompressed `newc` archives, one for bootstrap and one for the customer image. It reads both archives through the same stream used to hash the signed EIF. Duplicate selected files, hard links, symlinks, special files, ambiguous paths, bootstrap entries at application paths and extra archives are rejected. Other regular files can be present. The result identifies the selected archive members. The live-client check below separately observes one deployed session.

To replay the measurement comparison on five small inputs, run `python3 tee/release/check_eif_reference.py /path/to/aws-nitro-enclaves-image-format` with an AWS v0.8.1 checkout and the repository's Rust dependencies available offline. The checker pins the hashes of the AWS source files it uses.

To exercise one deployed session, run the same command on the trusted ARM64 Linux
client host with `--live-relay HOST:PORT` set to the operator's relay. The host
needs a trusted clock, entropy and a private temporary directory that permits
execution. After the offline checks pass, the verifier runs a byte-checked copy
of the selected client with a byte-checked copy of the signed policy. The client
creates a fresh challenge, checks the Nitro offer and completes the Noise request.
The input is the public reference question `What is 2 + 2?` with an eight-token
budget. Acceptance requires exit status zero and the exact output `2 + 2 = 4.`.

The resulting JSON records the signed release and the session observed on that
host, including the relay, time interval and public question and answer. A third
party relying on this local observation must trust the observing host. The independent offer archive below records a separate challenge. Measuring
acceptance probabilities and proving the real/ideal theorem remain open. [Reference request](../assurance/evidence/encrypted-model-linux-2026-11-28.json)

The `conditional_wire_signature` result connects the selected signer's SEC 1 key, the SHA-384 digest and the complete 96-byte signature to the numerical verification theorem. The release report identifies the exact input splitter, key-copy and curve proofs through their pinned evidence hashes. The native execution conditions for `signer_public_key` and blinding still apply. [Wire-input verification](../proof/client-p384-encoded-equation/README.md)

Both service profiles use the same trusted-client ELF. In `client_signature_verification`, the `conditional_numerical_equation` field ties its ES384 comparison to the standard P-384 verification equation. The result requires a correctly decoded signer key, live native arithmetic storage and the documented helper contracts, including completion of all six field operations at each reached blinding. Both ARM CPU profiles verified four certificate links and the COSE signature in the archived AWS sample at its historical timestamp. Its signed service claims failed this application's policy. The report keeps `complete_native_ecdsa_proved` false while the machine-level conditions remain open. Qualifying a deployed service also requires a fresh offer under the operator-approved policy. [Numerical ES384 proof](../proof/client-p384-equation/README.md) · [Native signing input](../proof/client-cose-signature/README.md) · [Client decision](../proof/client-p384-verdict/README.md)

The same field reports the two full-width modular products, the inverse exponent, and the affine-coordinate theorem selected for the callback. Its certificate-link evidence records the four historical parent-to-child checks and the public key returned for COSE verification. Its SHA-384 caller evidence binds the original Rust/EVP execution to the numerical init, update and final theorems under the recorded provider contracts. [Certificate and COSE link](../proof/client-certificate-links/README.md) · [Wide scalar reduction](../proof/client-p384-wide-remainder/README.md) · [Hash caller](../proof/client-sha384-rust-evp/README.md)

Both scalar inputs to the native signed-digit recoder now have a bit-length proof for either setting of OpenSSL’s constant-time flag. A flagged BIGNUM requires readable storage through its full capacity. The release also binds all six calls to the prime-field addition routine in the linked point-addition and point-doubling methods. For canonical inputs this routine returns the canonical sum modulo the field prime, including when the sum carries into a seventh word or the destination aliases an input. [Scalar object flags](../proof/client-p384-scalar-flags/README.md) · [Prime-field addition](../proof/client-p384-field-add/README.md)

Within `client_signature_verification.arithmetic`, the release checks that the 486 multiplications used for order inversion reach the linked six-limb multiplier with the same modulus and low-word inverse. It also checks the scalar sources, signed-digit routine and point loop that feed the final affine-coordinate call. The conversion checks match the native call sites to both ends of the inversion scan, the physical width of the conversion constant, and the canonical input bound of its word reducer. The result assumes a correctly configured context, valid storage and normal helper behavior. Both release profiles select the same client proofs. [Forward conversion](../proof/client-p384-mont-encode/README.md) · [Reverse conversion](../proof/client-p384-mont-decode/README.md) · [Order-inversion schedule](../proof/client-p384-inverse-window/README.md) · [Montgomery product](../proof/client-p384-mont-product/README.md) · [Signed-digit recoding](../proof/client-p384-wnaf/README.md) · [Point multiplication](../proof/client-p384-point-mul/README.md)

The point-multiplication report identifies the actual addition and doubling methods, their shared doubling destination for equal points, and the group-law theorems for their decoded field operations. The Montgomery-product report covers all 48 short ordered width pairs alongside the six-by-six multiplier. The remaining field and representation contracts apply to both release profiles. [Point addition](../proof/client-p384-point-add/README.md) · [Point doubling](../proof/client-p384-point-double/README.md) · [Short products and squares](../proof/client-p384-mont-short/README.md)

### Observe a public request from the pinned client

Use one launch of the approved one-request enclave to archive its offer and the reference answer from the same client process. Run capture on the trusted ARM64 Linux client host with its normal entropy source, a private executable temporary directory, an accurate clock shared with the client and access to the child’s socket descriptors under `/proc`. Capture and replay both authenticate the operator’s release, recompute PCR0–2, check the embedded service and model, and verify the signed client and policy. Select the service profile whose ELF matches the operator’s release. The example uses `framed`. [Profile identities](#match-the-signed-release-to-the-arm64-application-proofs)

Build the public-offer verifier on a trusted host. For the standard package policy, the following build uses the verified byte decoder. The release report records the scope under `packaged_policy_bytes_match`. For other supported policy encodings, the [separate-offer procedure](#archive-a-separately-issued-public-nitro-offer) gives the build command for the original verifier.

```sh
source scripts/env.sh
python3 proof/packaged-offer/build_helper.py build --output /trusted/bin/verify-packaged-offer
session_args=(
  --directory /trusted/release
  --verification-key /trusted/pinned-signing-public.pem
  --trusted-client /trusted/bin/nitro-client
  --service-profile framed
  --offer-verifier /trusted/bin/verify-packaged-offer
  --archive /trusted/observations/client-session.json
)
python3 tee/release/qualify_client_session.py capture "${session_args[@]}" \
  --expected-verifier-sha256 "$TRUSTED_VERIFIER_SHA256" --relay HOST:PORT
```

The observer starts a byte-checked private copy of the client. It identifies the loopback connection using the socket inode on that process’s own file descriptors before contacting the relay. The client reads the fixed public question `What is 2 + 2?` with an eight-token limit. The observer forwards seven framed messages on that connection and checks the receipt against SHA-256 of the encrypted response. Publication requires the exact client output `2 + 2 = 4.`, successful process exit, client EOF and independent offer approval for the observed challenge and signed policy. An incomplete session leaves the archive path available for a later run on a new enclave launch. [Observer](release/observe_client_session.py) · [Capture and replay](release/qualify_client_session.py)

Version 2 archives retain the public payload of each of the seven fully forwarded frames, including both Noise handshake messages and the encrypted request. Capture and replay expose them in order in `wire_frames`, with the protocol direction, whole-second forwarding time and the four-byte big-endian length header followed by the payload in `wire_hex`. The direction identifies the protocol endpoint role on the observer’s connection. The trusted collector establishes the observed bytes and timing. The separately reviewed verifier checks the signed offer, and the receipt matches the encrypted response. A version 1 archive can still be replayed. Its three missing payloads give `wire_frames` a value of `null`. Partial writes and syscall timing require separate observations. Retain the printed archive SHA-256 with the observer’s identity and build provenance in an independently authenticated record. The verifier digest is optional on the command line and should come from the trusted build record when supplied. Offline replay accepts a separately reviewed verifier build.

```sh
python3 tee/release/qualify_client_session.py replay "${session_args[@]}" \
  --expected-verifier-sha256 "$TRUSTED_REPLAY_VERIFIER_SHA256" \
  --expected-sha256 "$TRUSTED_ARCHIVE_SHA256"
```

Replay verifies the original signed offer at the recorded offer-forwarding second and recomputes the public receipt. Pass `--verify-eif-bootstrap` during capture or replay to check the paired client, signed EIF and offer in one invocation. The `measured_offer` field reports the verified EIF, kernel and model identities, the three measured PCRs, the hash of the exact attestation document, and the measurement and report data accepted by the client verifier. The report-data digest binds this challenge and responder key to the service, model, tokenizer and channel configuration. The trusted observer supplies the link to one execution. Unique epoch ownership requires separate evidence. On a common nondecreasing clock, the client’s own verification falls between the time the observer had the complete offer in hand and the time it forwarded the first client handshake message. The report returns those two bounds. To check offer approval at every possible whole second for that client read, add `--verify-client-clock-window` to replay. The helper checks the exact challenge, offer and policy at each second. A window wider than 330 seconds cannot satisfy the service’s freshness rule for a single document. A failure of this optional check leaves the original observation available. The observer supplies the historical execution, clock, process identity and stdout provenance. The receipt records the client’s local send. Establishing receipt consumption, enclave teardown or a deployment-wide failure probability requires separate evidence.

The signed-release report’s `same_client_session` field selects the [client source proof](../proof/attested-client-session/README.md), [seven-frame proof](../proof/client-session-frames/README.md), [verification-time proof](../proof/attestation-clock-window/README.md) and [ARM64 historical rejection](../proof/observed-client-native/README.md). It records whether the authenticated policy is the standard byte encoding and compares source fingerprints with the signed release build inventory. The five-frame native model-answer recordings begin at an already approved handshake. The ARM64 historical run ends at offer rejection. Each archive retains its original scope.

The [ARM64 client build comparison](../proof/client-session-build/README.md) follows the ordinary client from its recorded source revision through the source used for the session theorem. It compares optimized Rust bodies, a native TCP framing object and complete linked instruction ranges from the selected client. The report identifies differences in image layout and in the connection routine’s panic source line. The independently authenticated client SHA-256 continues to select the deployed executable.

### Archive a separately issued public Nitro offer

The pinned client keeps its challenge and signed offer inside its own session. The public-offer tool opens a separate connection, generates a fresh 32-byte challenge, reads one framed offer and closes the connection. Use a dedicated launch of the selected one-request enclave. The pinned-client application check above needs its own launch.

Build the offer verifier from the reviewed checkout on a trusted host. The helper uses the existing client approval code, pinned AWS Nitro root and P-384 implementation. It receives a signed policy snapshot, an expected challenge and the observer's verification time. Its result includes the offer digest, responder public key and authorized request and response limits. [Rust verifier](nitro/examples/verify-public-offer/main.rs) · [Capture and historical replay](release/qualify_offer.py)

```sh
cargo build --manifest-path tee/Cargo.toml -p confined-nitro --example verify-public-offer --locked --offline --release
offer_args=(
  --directory /trusted/release
  --verification-key /trusted/pinned-signing-public.pem
  --trusted-client /trusted/bin/nitro-client
  --service-profile framed
  --offer-verifier tee/target/release/examples/verify-public-offer
  --archive /trusted/observations/offer.json
)
python3 tee/release/qualify_offer.py capture "${offer_args[@]}" --relay HOST:PORT
```

For an observer build with an independently authenticated executable digest, add `--expected-verifier-sha256 "$TRUSTED_VERIFIER_SHA256"` to the capture or replay invocation. The tool hashes the private executable snapshot it will run and checks the digest before use. Replay can select a separately reviewed build and reports its hash alongside the original collector’s verifier hash. The operator’s release-signing key authenticates the signed release. The observer’s build provenance identifies which source produced the helper.

Substitute the approved service profile, relay and locally trusted paths. Both capture and replay verify the signed release, recompute its PCRs and check the embedded EIF payloads. Capture publishes a new archive only after the complete offer passes verification. Retain the printed `archive_sha256` in an independently authenticated operator or reviewer record together with the identity of the observing host. For later review, obtain that digest independently and supply it to the replay command.

```sh
python3 tee/release/qualify_offer.py replay "${offer_args[@]}" --expected-sha256 "$TRUSTED_ARCHIVE_SHA256"
```

For the standard 675-byte package policy, the [packaged-offer verifier](../proof/packaged-offer/README.md) reads the PCRs and deployment hashes directly from the authenticated bytes. The release report records `packaged_policy_bytes_match`. When it is true, the verifier built below can be supplied as `--offer-verifier` on the same capture and replay commands.

```sh
source scripts/env.sh
python3 proof/packaged-offer/build_helper.py build --output /trusted/bin/verify-packaged-offer
```

The [historical offer verification proof](../proof/offer-qualification/README.md) binds the typed approval core to the original COSE bytes, embedded AWS root and exact observer time. It assumes the policy conversion, cryptographic primitives and correspondence between the reviewed source and executable.

Replay verifies the AWS-signed evidence and its challenge, key, policy and freshness at the recorded observation time. The trusted host supplies the original clock, entropy and provenance of the digest. A successful archive establishes one accepted offer in that separate session. The pinned-client exchange, the frequency of failures, accurate simulation of issuance, and enclave teardown each need their own evidence.

The verifier binds the chosen service to the native startup and lifecycle proofs.
The controller reaches its first NSM call exactly when its pre-secret hardening
checks succeed. Those checks close inherited output routes under Linux
descriptor semantics. The supervisor's one-fork and park guarantees still
depend on guest and platform behavior. [Bootstrap and guest evidence](../proof/native-lifecycle/HARDENING.md) · [Worker and supervisor](../proof/machine/lifecycle/README.md)

Both service profiles also select the native Nitro request encoder. The
`service_nsm_request` field identifies the per-ELF report, entry at
`0xb139a4`, and stop at the ioctl instruction `0xb891ac`. From an unpoisoned
issuer with valid separated memory and successful allocator returns, every
32-byte binding reaches that instruction in the canonical 77-byte attestation
request. The output iovec permits a 12,288-byte response. The offline check
authenticates the packaged service and selects its software proof. Kernel
delivery, the device's response and truthful issuance are platform assumptions.
The optional live session reports the trusted client's actual outcome separately.
[Native request proof and reproduction](../proof/nsm-issuer/README.md#every-32-byte-binding-from-service-entry-to-ioctl)

For either service ELF, `attestation_document_to_client` selects the successful
issuer return and follows the document into the client’s offer buffer. A
canonical ioctl response can contain 0 through 12,262 document bytes. An empty
document stops before the offer. With a successful allocation, completed socket
writes and reads, and ordered byte-preserving relay forwarding, the client
borrows the same nonempty document starting at offset 180 of the framed stream.
The report lists the selected service’s request, return, interval and offer
hashes, the client approval report and the embedded root digest. Its software
fixture used a historical document and the unchanged client rejected it before
Noise. [Issuer return](../proof/nsm-issuer/README.md) · [Offer wire](../proof/offer-wire/README.md)

The client’s covered approval path accepts canonical ES384 documents of 364
through 12,262 bytes when the envelope, claim, certificate, signature, time,
challenge binding, measurement and deployment-policy conditions hold. It then
passes the offered responder key and authenticated report binding into Noise.
Truthful device issuance, the trusted clock and root, and association with the
intended remote peer remain external conditions. [Client approval](../proof/client-approval/README.md)

The application proof covers normally completed requests under its admission, memory, floating-point and callee conditions. For a matching responder send, the client receipt proof identifies the exact opened record and the digest of its ciphertext, including partial socket writes. Both use the selected service image. [Application result](../proof/model-decoder/APPLICATION-RESULT.md) · [Client receipt](../proof/model-decoder/APPLICATION-RECEIPT.md)

The verifier binds the native owned-model loader, the complete numerical SHA-256 call and the actual 32-byte approval comparison to the signed service and checkpoint. Each accepted profile reports the HOL statement hashes for the decision and successful return. Both studied binaries returned every byte of that checkpoint in the independent native tests. On ordinary successful execution, the session passes the same private allocation and length to the decoder constructor. [Owned loader and Linux I/O](../proof/model-decoder/OWNED-LOADER.md)

The responder proof tracks the derived traffic keys into the service. Outbound sealing retains its primitive and framing contracts. The client records bind the single-update SHA-384 digest, X25519 computation and HKDF-to-record path to one client executable and source revision. [Responder keys](../proof/model-decoder/FINISHED-CHANNEL.md) · [Transport seal](../proof/model-decoder/TRANSPORT-SEAL.md) · [Client digest](../proof/client-sha384/evidence-one-update.json) · [Client X25519](../experiments/static-sha256/client-x25519-evidence.json) · [Client writer](../experiments/static-sha256/client-hkdf-record-evidence.json)

For both ELFs, `service_accepted_socket` binds the lifecycle and response-frame
proofs to this worker’s accepted Linux descriptor. The request read, encrypted
response write and receipt read use that same locally owned descriptor on the
ordinary `accept4` path. The output includes the selected machine and socket
report hashes and the digest of the complete per-image observer row. Sixteen
QEMU cases per ELF used AF_UNIX listeners, including a decoy peer and partial
writes. Remote client identity and delivery over a deployed vsock depend on
the channel and platform. [Accepted connection and observer](../proof/model-decoder/ACCEPTED-SOCKET.md)

For either selected service, `service_transport_open.public_entry_to_public_return` identifies one closed ARM64 execution from Snow’s public entry at `0xb41eac` through the original caller return. It reads the supplied key, nonce, associated data and encrypted wire record. It covers every ciphertext length from 1 through 65,519 bytes under the theorem’s code, capacity and memory-layout conditions. The service admits at most 16,401 ciphertext bytes. A matching RFC 8439 tag returns every plaintext byte and the length. A mismatch retains the copied ciphertext and returns error 6. The qualifier checks the complete native copy, both per-image vector reports, the public proof report, and the transcript and statement hashes. The detached result remains available at `detached_entry_to_public_return`. [Public theorem and evidence](../proof/model-decoder/TRANSPORT-PUBLIC-OPEN.md)

For both profiles, `service_first_request_key_origin` binds the public open to the successful worker’s own responder handshake. Its first request uses the first Split output, T1, with nonce zero and empty associated data. Each profile selects its own native caller replay and full service ELF. The framed selection also checks the 119 provider snapshots against the original kernel inputs and binds its own offer and decrypt reports. The caller assumes the documented helper, memory and I/O contracts. Associating the worker’s socket with a remote peer requires separate evidence. [Original responder](../proof/model-decoder/RESPONDER-OWNER.md) · [Framed responder](../proof/model-decoder/FRAMED-RESPONDER-OWNER.md)

Both service selections use the same full client executable. Its verified first writer produces a 48-byte first flight on success. The `client_second_flight` field identifies the continuation from the accepted Ready object through the returned channel, with T1 for sending and T2 for receiving. It retains the selected keyed reader’s authentication verdict and provider and stream contracts. The qualifier checks all six client kernel statements. The paired socket observations identify the original responder as their reference on both selections. The original constructor and honest-peer agreement also remain in `service_constructor_and_agreement_sha256` for the original selection. [Selected client second flight](../proof/model-decoder/CLIENT-SECOND-FLIGHT.md) · [First writer](../experiments/static-sha256/client-standard-writer-evidence.json)

The `first_flight_stream` field links that client’s native four-byte header and 48-byte payload writes to the selected worker’s first-flight reader and the public packet-game stream proof. It checks the client’s Linux sendto path for partial writes, EINTR and terminal errors. On the service side it checks the matching recvfrom classifier for syscall 207, the received peer and tag bytes, the reader’s zero/nonzero DH branch and its empty-message authentication call. Identifying sent and received bytes requires faithful delivery of that prefix. The game comparison additionally requires a compatible public-event history, context and schedule. Relay identity, hardware issuance and a deployment-wide timing law remain external. [Client write proof](../proof/model-decoder/first_flight_client.md) · [Responder evidence](../proof/model-decoder/first_flight_responder-evidence.json) · [Public stream proof](../proof/noise-packets/flight_stream.rs)

Within `first_flight_stream`, `service_tag_verdict` checks the selected reader’s nonzero DH route. The original cold kernel and both separately extracted service images identify the Snow result for the actual second expand key, nonce zero, transcript and received tag. Equality commits the new state and returns the received peer. A mismatch keeps the preceding state and reaches handshake error 4 before response randomness. Both paths clear the 32-byte installed key. With successful response generation, writing, Split and cleanup, the original worker supplies its 48-byte reply to the same service’s verified frame writer. The submitted bytes follow a prefix of `00000030` and that reply under ordinary I/O. The output names the selected service, original reference kernel, five statement hashes and the per-image response-frame proof. [Native verdict and assumptions](../proof/model-decoder/first_flight_verdict.md)

The adjacent `client_response_ingress` field checks the selected client’s actual `recvfrom` loops for the second flight. A complete 48-byte reply reaches the keyed reader with the original Started state, peer bytes `[0,32)` and tag bytes `[32,48)`. Zero or oversized lengths fail after the header. Short positive lengths fail after their declared bytes have been read. `EINTR` retries the same suffix. EOF and other errors return the I/O variant through the original caller return under ordinary cleanup. The profile binds its own worker and frame-writer reports and the shared client’s reader statement. Equating this stream with that worker’s reply requires faithful ordered delivery. [Native client ingress proof](../proof/model-decoder/second_flight_ingress.md)

The `native_transport_handoff` field connects the first protected request and response to the
selected client ELF, service ELF and signed Qwen weights. On the client, the call at
`0x3840b0` seals the request with the first Split key (T1). The service opens it with T1,
then seals the response with the second Split key (T2) at `0xb0e364`. The client retains
T2 and the eight-byte request ID until the response open. Each direction starts with Noise
nonce zero and empty associated data. The selected service accepts request wire bodies
from 25 through 16,417 bytes. The client accepts response wire bodies from 26 through
61,466 bytes. The report identifies both callers, their native cryptographic entries and
the service's response writer, receipt reader and digest call. These are endpoint results
for an accepted handshake. Relating the endpoints requires matching keys and ordered delivery
on the same connection. [Client handoff](../proof/model-decoder/client_transport_handoff_evidence.json) ·
[Client request Seal](../proof/model-decoder/client_request_seal_evidence.json) ·
[Service handoff](../proof/model-decoder/service_transport_handoff_evidence.json)

The `paired_native_sessions` field selects the recorded executions of the pinned client and both service images on distinct local sockets. The verifier matches the model, client and service digests, the private records for the selected model answer, and the native decisions when the relay exchanged only the encrypted responses or only the receipts. Each release identifies the companion image used in the experiment. All seven paired schedules start with previously approved peer inputs. [Native traces, inputs and replay instructions](../proof/model-decoder/interleaved_peers.md)

The `ordinary_worker_teardown` field binds the checked worker cleanup to the signed service binary. Its `retired_decoder_stack` entry records the 8,168-byte interval at bounded-chat return and the two proved lower bounds at normal response-write entry. At least 256 bytes have been overwritten, of which at least 88 are zero. The field also records that full session erasure remains unproved. [Stack lifetime and path conditions](../proof/retired-decoder-boundary/README.md)

The `application_receipt_verdict` field binds the selected client’s application response decision to its production parser and protected receipt decision. After a successful transport open, the client checks the returned length, response type, all eight request-ID bytes and status. Each valid status from 0 through 3 triggers a framed 32-byte SHA-256 digest of the encrypted response, including its tag. A nonzero status requires an empty body. Authentication failure and authenticated invalid records skip the write. A receipt write error returns private I/O error 3 even if the peer has already received a prefix. The nested `native_client_response_open` result follows the actual receive key in Awaiting through the client’s open at `0x5137d0` and back to `0x3857a0`. For every admitted response, the client compares the full RFC 8439 tag with zero nonce and empty associated data. On equality, counter-one ChaCha20 recovers each plaintext byte. The result combines eight existing HOL Light statement fingerprints with client instruction checks in two solvers. It assumes the linked vtable, a live aligned stack and separate valid input and output allocations. The remote sender’s key and the delivery of its ciphertext require their own correspondence. The release selection also verifies the numerical receipt digest over every admitted response length. [Native response open](../proof/model-decoder/client_response_open.md) [Client verdict and socket checks](../proof/model-decoder/client_application_verdict.md)

The same field selects the service ELF and its own frame report. On a successful response write and receipt frame read, the worker calls its linked digest provider. A short receipt is rejected after hashing. A full 32-byte receipt succeeds only if every byte matches. The nested `numerical_receipt_hashes` result identifies both linked digest routines, their distinct calling conventions and return addresses, and numerical coverage of all 61,441 ciphertext lengths from 26 through 61,466. All 102 padding and length partitions run on each selected image. Equating the two endpoints’ bytes requires faithful delivery on the selected connection. [Service verdict evidence](../proof/model-decoder/service_receipt_evidence.json) · [Numerical digest proof](../proof/model-decoder/response_digest.md)

The `client_second_flight_tag` field selects the same client’s original keyed
reader call at `0x3845e0` and the public open adapter at `0x5137d0`. Under the
linked code and memory conditions, the reader accepts at `0x3845f0` exactly
when the received 16-byte tag matches the RFC 8439 tag for the supplied 32-byte
key, nonce zero, 32 bytes of transcript associated data and empty ciphertext.
Acceptance returns zero plaintext bytes. A different tag reaches `0x384780`.
Both paths clear the 32-byte installed key. The report identifies the nine
machine statements and the layout witness, their transcript and two QEMU vector
profiles. The caller’s key origin and the attestation chain have separate proof
conditions. [Native client tag proof](../proof/model-decoder/CLIENT-OPEN.md)

The handshake merge extended a replay driver pinned by the earlier inbound and outbound transport records. Replaying the transport checkers with their mutation controls and original kernel transcripts at `9bcfb88` reproduced all four published per-image report hashes byte for byte. The original evidence records retain their historical input hashes. [Inbound reports](../proof/model-decoder/transport-open-evidence.json) · [Outbound reports](../proof/model-decoder/transport-seal-evidence.json)

The receipt attributes the packaged files and EIF inspection to the trusted builder. Measured bootstrap, live Nitro attestation, independent client-policy distribution, Linux delivery and physical erasure retain their separate obligations. The development tests use temporary keys and synthetic EIF measurements.

## What is bound

- The Git commit, explicit dirty state, complete repository input-file inventory
  and hashes. Ignored source files are also inventoried and counted as dirty
  when untracked. Build outputs, `.git`, `.tools`, Codex task metadata and Python
  caches are excluded from this repository inventory. Symlink input files or
  directories are rejected instead of silently following unrecorded inputs.
- All actual Cargo dependency trees, including path-based Verus sources and
  root-only test dependencies, using both workspaces' locked offline Cargo
  metadata. Repository dependencies such as the vendored
  NSM driver are covered by the repository inventory. Root Rust, tokenizer
  binary tables, root/TEE lockfiles, build scripts and configuration are included.
- Resolved dependency graphs and features for tests and the service target,
  plus Cargo's actual compiled-unit features/profile reports. Both release
  binaries must be compiled with the `service` feature and without `client` or
  default features. Command/feature drift rejects the receipt.
- Rust/Cargo/Verus/Python/C compiler versions and executable hashes, Verus's
  executable/solver/precompiled-library directory and Rust sysroot libraries.
  External Cargo configuration and unapproved environment compiler/feature
  overrides are rejected. Repository Cargo configuration is hashed.
- Exact proof/test/build argument vectors, successful exit codes, log bytes,
  model-test input and produced service/relay bytes. Inputs are captured before
  and after the work and must match; packaging rechecks them again.

A fresh Cargo target directory prevents previously modified cached binaries
from being approved merely because Cargo reports them as up to date. Dependency
source hashing does not replace dependency review or supply-chain approval.
The packaging script holds an exclusive output-directory lock and uses a Docker
tag derived from the signed build receipt so parallel checkouts cannot replace
one shared tag. After an uncatchable termination, remove a stale
`target/nitro/.build-lock` only after confirming that its build has stopped.

## Limits and trust

The builder, filesystem and installed toolchain remain trusted. Before/after
hashing detects ordinary concurrent edits; it is not an atomic filesystem
snapshot and does not defeat a malicious build host that changes inputs and
restores them between observations. System linker/kernel/container behavior is
not formally verified. The signer must review and authorize the source and
dependency snapshot it signs; a signature from a compromised or wrongly trusted
operator key proves no useful approval.

Docker/Nitro CLI versions and binaries are recorded at EIF finalization. Exact
EIF bytes are signed, but this does not establish repeatable EIF measurements or
the absence of nondeterminism in the kernel/bootstrap/image toolchain. Hardware
acceptance still needs genuine attestation and lifecycle tests against those
approved measurements. Withdraw vulnerable measurements and signing keys through
the trusted policy-update process.

The regression suite uses temporary fixture keys only. It checks signature
tampering/wrong keys, missing checks, failed or edited logs, source/dependency
drift, feature/flag drift, changed binaries, dirty candidates, ignored source
inputs and source symlinks. These negative tests verify the gate's rejection
behavior; they are not a substitute for the underlying formal proofs.

## Observable-confidentiality checks

The required candidate/build checks include the observer, client/freshness,
lifecycle and network-effects proof regression groups in addition to the full
boundary and concrete producer proofs. The [claim inventory](../docs/observable-confidentiality.md)
separates checked executable decisions, symbolic confidentiality, and native
OS/crypto adapter premises. A successful signed build does not discharge those
platform premises or provide a computational proof of Noise. The
[stronger assurance plan](../docs/formal-assurance-plan.md) separates the remaining
implementation/compilation proofs from hardware acceptance and operational
approval.
