# Nitro handoff for the V1 application-security proof

Start on the Nitro host by qualifying one operator-approved release, then capture one fresh stock-client session and replay it independently. The software reference work for both development profiles is archived on `main`. No operator-approved package or fresh production witness was available on the machine that prepared this handoff.

## Resume from a clean checkout

A local x86-64 hardware test found that Nitro emitted a signed CBOR map the
archived client grammar rejects. A client with support for that encoding
completed three live requests against the same enclave image. Before signing a
first release, select the client and verifier that will handle live evidence
and qualify their exact ARM64 identities. [Hardware result and client change](tee/nitro/README.md#local-client-hardware-test)

Use Bash and a fresh clone on the trusted observer host. Use the same checkout revision on the capture and replay hosts. Record its commit ID and verify the archive and proof input hashes below. The archived package checks ran on source `7266b5e2bc5f1dd3a0456daf82cde30ce193ba6a`.

```bash
set -euo pipefail
git clone https://github.com/uiuc-kang-lab/verify-zdr.git
cd verify-zdr
git rev-parse HEAD
test -z "$(git status --porcelain)"
printf '%s  %s\n' 5d1c81ed66d7e10ca89c8a9acd3204c9602382bd30a6ffd80405838dd749735b assurance/evidence/reference-release-profiles.json \
  33d9b9b5f6d37de523eea65d0c4211c25aa4d55a51ac637ca22d5b25b1d083a9 assurance/security-experiment.md \
  0f0f378236c74bb1b252ac400ad2adf51e831e5a5d3726729c355832380a0131 proof/ideal-attestation/joint_environment.rs | sha256sum -c -
```

Each reference profile selected 226 proof fields. The catalog names 212 results. The common stock ARM64 client has SHA-256 `4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38`. Each reference EIF contains 1,213,869,750 bytes. Use the archive for PCR0–2, boot inputs and proof-map digests. The operator separately authorizes a specific release, signer and tenant policy. [Development archive](assurance/evidence/reference-release-profiles.json) · [Release evidence](assurance/RELEASE-EVIDENCE.md)

| Development profile | Service ELF SHA-256 | Reference EIF SHA-256 | Evidence paths |
| --- | --- | --- | ---: |
| original | `dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d` | `0f6cb80d3c379e03b32c9997fa497beb195f9c28c7cb7b916ed61077ec32dcb3` | 381 |
| framed | `d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded` | `8ce095f87d4cfcb347c853c5676b9639772037ff1a15e6caa45f67c9fa841794` | 379 |

## Collect the operator and observer inputs

Set these shell variables from the indicated sources on each host. Use absolute paths. Keep private signing material in the authorized observer's custody. Package qualification and replay require public verification material only.

| Variable | What to supply |
| --- | --- |
| `RELEASE`, `PROFILE` | Directory of the operator-approved signed package and the selected profile, `original` or `framed`. It contains `release-receipt.json`, its `.sig`, `service.eif`, `measurements.json`, `client-policy.json`, `nitro-relay`, and `image/{service,model.bf16,deployment.json,Dockerfile,MODEL-LICENSE}`. Confirm tenant approval and current policy status with the operator. |
| `RELEASE_PUB`, `RELEASE_SPKI`, `RECEIPT_SHA` | Operator public verification key, its independently authenticated lowercase DER SubjectPublicKeyInfo SHA-256, and the independently selected SHA-256 of the canonical signed receipt content. A signature file has its own digest. |
| `CLIENT`, `OFFER_VERIFIER`, `VERIFIER_SHA` | Selected trusted client executable, reviewed native offer-verifier executable and its independently approved SHA-256. A trusted build environment can use `python3 -B proof/packaged-offer/build_helper.py build --output /absolute/new/path` with the pinned Rust toolchain, vstd checkout and offline Cargo cache. With a reviewed prebuilt verifier, ordinary package selection reads tracked files from the fresh clone. |
| `OBSERVER_PUB`, `OBSERVER_SPKI` | Authorized observer public verification key and its independently authenticated DER SPKI SHA-256. This role uses a distinct signing key. |
| `QUAL_SHA` | The canonical offline qualification digest selected by the reviewer for this exact production package and proof checkout. If this is the first qualification, run the offline step below, have the reviewer reproduce and record the digest through an authenticated channel, then set this variable. |
| `OBSERVER_SIGNING_KEY`, `AUTHORIZED_RELAY` | Capture only. Path to the authorized observer signing key usable by the wrapper's noninteractive OpenSSL invocation, and the dedicated one-use `HOST:PORT` relay. An observer with a different custody interface must arrange an approved signing procedure before capture. |
| `EVIDENCE_PARENT` | Existing access-controlled directory outside the checkout for qualification output, captured archive, and replay receipts. Use a new run directory per attempt. |

Use Python 3.10 or later for qualification and acquisition. Building the optional verifier helper requires Python 3.11 or later. The observer needs native AArch64 Linux for the selected stock client, a native verifier, a synchronized clock, an executable temporary directory, and same-user access to the client's procfs socket records. A separate authorized Nitro parent can host the relay. On the parent, inspect its existing state before considering a launch. The NSM device is inside the enclave. [Nitro deployment](tee/nitro/deploy/run-once.sh) · [Observer workflow](tee/release/WITNESSED-SESSION.md)

```bash
# On the observer
uname -srm
command -v python3 openssl sha256sum
python3 -c 'import sys; sys.exit(0 if sys.version_info >= (3, 10) else "Python 3.10+ required")'
timedatectl show -p NTPSynchronized -p TimeUSec

# On the Nitro parent
nitro-cli --version
nitro-cli describe-enclaves
systemctl is-active nitro-enclaves-allocator.service
ls -l /dev/nitro_enclaves /dev/vsock
```

## Verify the package offline

Run the remaining Bash blocks from the pinned checkout. Use one shell on the observer for qualification and capture. A failed check ends that step. Keep a copy of the approved package and exact verifier for historical replay.

```bash
set -euo pipefail
umask 077
: "${EVIDENCE_PARENT:?set an existing protected directory}"
RUN_DIR=$(mktemp -d -- "$EVIDENCE_PARENT/verify-zdr.XXXXXXXX")
spki_sha() {
  openssl pkey -pubin -in "$1" -pubout -outform DER | sha256sum | cut -d' ' -f1
}
test "$(spki_sha "$RELEASE_PUB")" = "$RELEASE_SPKI"
test "$(spki_sha "$OBSERVER_PUB")" = "$OBSERVER_SPKI"
printf '%s  %s\n' "$VERIFIER_SHA" "$OFFER_VERIFIER" | sha256sum -c -
python3 -B tee/release/validate_application_release.py \
  --directory "$RELEASE" --verification-key "$RELEASE_PUB" \
  --expected-release-signer-spki-sha256 "$RELEASE_SPKI" \
  --trusted-client "$CLIENT" --service-profile "$PROFILE" --verify-eif-bootstrap \
  > "$RUN_DIR/qualification.json"
python3 - "$RUN_DIR/qualification.json" "$RECEIPT_SHA" <<'PY'
import json, sys
with open(sys.argv[1]) as src:
    report = json.load(src)
if report["signed_release_sha256"] != sys.argv[2]:
    raise SystemExit("signed receipt differs from authorized content")
print("Candidate qualification", report["offline_qualification_sha256"])
print("Measured PCRs", report["pcrs"])
PY
```

Use the reported `offline_qualification_sha256` for independent review. Hashing the pretty-printed output gives a different digest. If the signed package fails measurement or source selection, record the first failing check and its artifact identity. A different client or service needs its own qualification. [Validator](tee/release/validate_application_release.py)

## Capture one fresh witnessed session

Use an already authorized relay if one is available. If the operator has authorized a new launch and allocated these resources, run the following in a separate terminal on the Nitro parent. Use the same approved package there. The loopback address applies when the observer runs on that parent. For a separate observer, use the operator-provided reachable endpoint. The launcher cleans up the enclave it started when the relay exits.

```bash
bash tee/nitro/deploy/run-once.sh "$RELEASE" 6144 2 127.0.0.1:8443
```

The relay accepts one TCP connection. Inspect a local listener with `ss -H -ltn 'sport = :8443'` to preserve that connection for capture. A retry after connection requires a fresh authorized session. For capture and replay, define the following array on the host performing the operation after setting `WITNESS` to the new destination or the transferred archive, respectively.

```bash
# Capture host
WITNESS="$RUN_DIR/witness.json"
```

```bash
# Shared by capture and replay
witness_args=(
  --directory "$RELEASE" --verification-key "$RELEASE_PUB"
  --expected-release-signer-spki-sha256 "$RELEASE_SPKI"
  --expected-release-sha256 "$RECEIPT_SHA"
  --trusted-client "$CLIENT" --service-profile "$PROFILE"
  --offer-verifier "$OFFER_VERIFIER" --expected-verifier-sha256 "$VERIFIER_SHA"
  --observer-key "$OBSERVER_PUB" --expected-qualification-sha256 "${QUAL_SHA:?set reviewer-approved digest}"
  --archive "$WITNESS"
)
```

```bash
python3 -B tee/release/qualify_witnessed_session.py capture "${witness_args[@]}" \
  --observer-signing-key "$OBSERVER_SIGNING_KEY" --relay "$AUTHORIZED_RELAY" --timeout 1800 \
  > "$RUN_DIR/capture.json"
sha256sum "$WITNESS"
```

Record the whole-envelope `witness_sha256` in an independently retained, authenticated record identifying this run. Retain the UTC window, profile, Git commit, receipt digest, PCR0–2, both public-key pins, verifier digest, qualification JSON, capture report and witness according to the operator's evidence policy. Transfer the archive and public inputs to the reviewer through authorized channels.

## Replay and record the result

On the review host, repeat the pinned checkout, public input checks and offline qualification. Set `WITNESS` to the transferred archive's absolute path, re-create `witness_args` above, and set `WITNESS_SHA` from the independent record. Replay works offline.

```bash
python3 -B tee/release/qualify_witnessed_session.py replay "${witness_args[@]}" \
  --expected-sha256 "${WITNESS_SHA:?set independently retained digest}" > "$RUN_DIR/replay.json"
python3 - "$RUN_DIR/replay.json" "$WITNESS_SHA" "$OBSERVER_SPKI" <<'PY'
import json, sys
with open(sys.argv[1]) as src:
    result = json.load(src)
checks = (result["operation"] == "historical_replay",
          result["witness_sha256"] == sys.argv[2],
          result["observer_endorsement"]["observer_spki_der_sha256"] == sys.argv[3],
          result["capture_proof_selection_bound"], result["distinct_public_signing_components_checked"],
          result["offer_verified_at_every_clock_window_second"], result["receipt_matches_response_ciphertext"],
          len(result["wire_frames"]) == 7, result["public_case"]["completed_response"] == "2 + 2 = 4.")
if not all(checks):
    raise SystemExit("incomplete witnessed session")
print("Verified one witnessed public session", result["witness_sha256"])
PY
```

A successful replay authenticates the observer’s record of one fresh challenge, stock-client approval, completed public exchange and matching ciphertext receipt. The record identifies the selected release, client, verifier and proof selection. Replay checks the historical challenge. The TCP record preserves attempted and returned byte counts and local call times on two observer sockets. Host trust, key custody, clock accuracy and release authorization are external premises. If any check fails, retain the failure and leave the production witness pending. [Collector and replay implementation](tee/release/qualify_witnessed_session.py)

## What the software proofs establish, and where to resume

V1 asks for one efficient simulator for every admitted host against every admitted environment. The environment sees host-public observations and addressed honest-client private results and may stop at any prefix. For the selected finite executions, the checked composition bounds this observer's acceptance difference using setup/packet costs and disjoint first discrepancies in the workload, native execution, entropy/key history and unexplained observations. If the total charged mass is `B` out of `W > 0`, the absolute acceptance gap is at most `B/W` and fair-bit guessing success is at most `(W+B)/(2W)`. Mapping both native execution laws to that population, supplying a lawful uniform simulator, and pricing its resources remain premises. There is no deployment-wide numerical bound. [Normative V1](assurance/security-experiment.md) · [Application theorem and open dependencies](assurance/APPLICATION-PROOF.md)

| Workstream | Result at handoff | Evidence needed next |
| --- | --- | --- |
| Responder access | The same stock approval test on two fresh challenges gives a conditional signing/collision bound for a frozen setup and its covered generator class. V1 start/connect alone supplies no fresh issuer with the matching continuing key. | Identify the authorized issuer, route, continuing key custody and permitted operations in **each** experiment. To claim separation, justify a real success floor and an ideal ceiling for every admitted simulator under the same observer. [Approval game](proof/joint-approval-game/README.md) |
| Concurrency and header timing | At a genuine addressed stop, the observer can read the returned header prefix. The proof follows short returns, interleaved owners and cancellation cuts. For `q` fresh fair binary choices and threshold `m`, the ideal pass probability is at most `min(1, Pr[Binomial(q, 1/2) ≥ m] + E)`, where `E` is the first uncertified fork mass while undecided. | Establish whether an authorized, same-connection length signal reaches the simulator before the first header byte for private inputs. The fixed public witness already determines `0000002f` (47). Its socket log cannot establish that feed. Connect remaining native I/O, timing and private callbacks at arbitrary cuts. [Returned prefixes](proof/returned-prefix-observer/README.md) · [Header deadline](proof/repeated-header-deadline/README.md) |
| Quantitative security | One stopped population keeps the same observer and charges each uncovered execution once. | Supply joint workload and entropy laws, primitive-game estimates, resource counts including failures, and residual mass for both arms. Keep example probabilities labeled as fixtures. [Bound and calculator](proof/stopped-entropy-application/README.md) |
| Interrupted disposal | CPU translation invalidation needs completed local barriers on every eligible CPU for the named epoch, together with protection against refills. An empty pending mask can precede completion. | Bind all copies and aliases to the epoch, maintain protection on every cancellation/stop, and establish device/IOMMU/DMA quiescence and disposal before reassignment with platform evidence. V1 permits indefinite protection of an epoch that never disposes. Worker exit or a witnessed request establishes only its own recorded effects. [CPU completion and custody](proof/completed-cpu-epoch-invalidation/README.md) |
| Production qualification | The original and framed development packages passed byte, bootstrap and profile selection checks. | Complete the capture and independent replay above for the operator-selected release. Record a distinct result for each additional profile or package. [Release evidence](assurance/RELEASE-EVIDENCE.md) |

Record the operator-approved inputs, exact run and replay outcome before changing the proof selection. A single measured session supplies a deployment witness. The uniform simulator, class-wide availability estimates and all-copy disposal proof remain separate deliverables.

## Fresh attestation remains an open V1 limitation

V2 gives both experiments the same epoch-scoped measured responder. The
checked simulator forwards the public handshake while the resource retains
the session key. The release owner can evaluate this target independently of
the V1 proof selection. [V2 target and replay](assurance/security-experiment-v2.md)

The stock client establishes an approved session before it reads the prompt from standard input. The real service generates a Noise keypair, binds its public key, the client’s fresh challenge and the deployment identity into a digest, and asks the Nitro Security Module to attest that digest. The private key stays with the responder for the handshake. In the ideal experiment, the simulator must reproduce the public offer. V1’s `Start` and `Connect` operations supply no explicit way to obtain a genuine fresh report and retain the matching responder. If approval fails, the normal stock client exits with the prompt still unread. The probability of approval in production and the end-to-end privacy bound remain unknown. [Stock client](tee/nitro/src/bin/client.rs) · [Service start](tee/boundary/src/server.rs) · [NSM request](tee/nitro/src/nsm.rs) · [V1 interface](assurance/security-experiment.md#ideal-service-interface)

An unsigned comparison used the archived `original` build recipe with `tee/boundary/src/server.rs` copied from the pinned proof checkout. It reproduced the entire selected service ELF. Copying `tee/boundary/src/effects.rs` as well produced ELF SHA-256 `4ff122a26d68f11fd60d9bfa4aa54aff389262e5f5cb36e4d86f57a2d501f8f2`. Its executable segment was identical. The only differences in the loadable segments were three stored Rust source line numbers. Use the original full ELF digest for release selection. [Historical build recipe](experiments/static-sha256/rebuild_selected.py)

### Plan for resolving the limitation

1. **Establish which operations V1 permits.** For each experiment, the proof owner should identify who receives the new challenge, who can request a report for the approved measurements, and who holds the matching key through the handshake. Include attacker-owned clients and any pre-existing public access to measured responders. Identify when each operation becomes available and how its cost fits the V1 budgets. The first milestone is either a construction using the current interface or a precise account of which capability it lacks. Giving the simulator a new hardware service would require a separately reviewed target. [Responder access and coverage](proof/approval-game-marginals/README.md)
2. **Witness the real route.** Once an operator approves and signs the exact release, run the stock client on a fresh challenge through the authorized one-use relay and replay the resulting witness independently. Retain the release, policy, client identity, PCRs and witness digest as described above. Count refusals, pending attempts and interruptions in any later availability estimate. A successful session establishes one accepted execution. A production approval rate needs a justified population and sampling method. [Capture and replay](tee/release/WITNESSED-SESSION.md)
3. **Prove the result for the same observer in both experiments.** If V1 permits a suitable responder, connect genuine issuance, the retained handshake key and the addressed application channel under one schedule. Cover rejection, short transfers, stops after issuance, and overlapping attempts. Show that the public bytes, timing, failures and private deliveries have the required joint behavior, and charge the simulator’s time and oracle calls. If the needed access cannot be constructed, use the stock approval test to check for a separation. That conclusion requires a justified real approval lower bound and an ideal upper bound covering every admitted simulator. [Retained channel proof](proof/issued-responder-application/README.md) · [Approval bounds and premises](proof/joint-approval-game/README.md)
4. **Review the claim.** Mark fresh attestation resolved for V1 only when the reviewed construction, its resource bound and its premises apply to the approved artifact tuple. If a separation is proved, record its scope and keep the positive V1 claim open. The other application-proof obligations have their own completion criteria. [Application proof criteria](assurance/APPLICATION-PROOF.md#remaining-proof-obligations)
