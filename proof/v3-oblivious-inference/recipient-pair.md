# Two-enclave recipient qualification

The production-model Qwen service runs in one non-debug Nitro enclave. A second non-debug enclave owns the enrolled Noise client, balanced gate, native publication stage, four read slots, and addressed recipient. Trusted guest initialization connects the origin and recipient over a private socketpair. Both processes share that guest’s measurement and trust domain. The host supplies a fresh 32-byte challenge and a public fixture selector. It receives one NSM completion document. [Origin entry](../../tee/nitro/src/bin/recipient_origin.rs) · [Measurement and private handoff](../../tee/nitro/src/recipient.rs)

## Historical v1 qualification

The public selector chooses an admitted or refused qualification case. The measured origin obtains the real Qwen service offer, verifies the enrolled policy through the unchanged client, and handles the private frame and publication in guest memory. The measured recipient checks the transferred slots, including the fixture bytes, before successful termination. Only then can the origin issue the completion document. Its signed user data binds the fresh caller challenge and the public fixture identifier. Its commitment covers only those two public values. [Measured pipeline](../../tee/nitro/src/bin/recipient_origin/pipeline.rs) · [Completion order](check_recipient_completion_order.py)

The host bridges encrypted traffic from the guest’s VSOCK connection on port 5110 to the Qwen service on port 5000. It checks the origin CID and retains the initial public service challenge and signed offer. The separate public control port 5120 accepts 33 bytes and returns a four-byte big-endian document length, the document and EOF. Replay verifies the pinned Nitro certificate root, signatures, guest PCR0–PCR2 and challenge-bound public fixture identity. It joins the signed module names of both documents to the two recorded launch IDs. Signed Nitro claims authenticate the service and recipient epochs. The Linux host reports CPU allocation, hugepage counts and cleanup. The measured origin requires an authenticated Qwen exchange before completing. The host associates the independently signed service offer with the recipient run. The completion digest covers the public fixture and caller challenge, so identifying a particular service epoch in that same run relies on the capture host. [Collector](recipient_pair_host.py) · [Replay](check_recipient_pair.py) · [Completion verifier](../../tee/nitro/examples/verify-recipient-completion.rs)

Both hardware fixtures returned a signed addressed completion. The admitted case used the public prompt `What is 2 + 2?` and checked the slots for `2 +` inside the measured guest. The refused case checked that all four slots held zero returned bytes after the fixed-length invalid input. The two fixtures used four distinct service and recipient launch epochs. Both runs restored the original enclave inventory, CPU pool and hugepage allocation. [Admitted replay](recipient-pair-fixture/admitted/replay.json) · [Refused replay](recipient-pair-fixture/refused/replay.json) · [Measured guest components](recipient-pair-fixture/guest-image.json)

## Service-bound v2 qualification

The v2 completion authenticates which signed Qwen service offer the measured origin forwarded to the enrolled client. Before signing, the origin joins the relay and retrieves the digest of the 32-byte service challenge, the four-byte big-endian offer length and the exact offer bytes, prefixed with the service-offer domain tag. The completion puts that digest after the caller challenge and fixture digest under a fresh v2 domain tag. The measured recipient still checks the private slots inside the guest. The quote discloses a commitment to the public transcript. [Guest implementation](../../tee/nitro/src/bin/recipient_origin.rs) · [Independent verifier](../../tee/nitro/examples/verify-recipient-completion.rs)

Replay chooses the receipt version from the enrolled image. For v2 it verifies the service signature and measurements, then checks the recipient signature against the same archived challenge and offer. This identifies the signed service epoch for the completed transaction. The admitted and refused hardware runs each used a different caller challenge, a different service challenge and separate recipient and service epochs. Substituting one run’s authenticated service offer into the other invalidates the recipient binding. The host still reports CPU allocation, wall-clock observation time and cleanup. [Admitted replay](recipient-pair-v2-fixture/admitted/replay.json) · [Refused replay](recipient-pair-v2-fixture/refused/replay.json) · [V2 enrollment](recipient-pair-v2-fixture/guest-image.json) · [Replay checks](test_recipient_pair.py)

## Rebuild and run

Use the checked release build image `sha256:92eabc84e3b51e5aaea3ec0f8886a46b92948e7384009a706c8b370164d12c98` with the workspace’s offline Cargo cache and Rust toolchain. The builder mounts the checkout at `/home/ssm-user/fv-zdr`, uses `CARGO_TARGET_DIR=/build/target`, 12 build jobs and `SOURCE_DATE_EPOCH=1`. It checks the final SHA-256 of each binary. Its output directory must be new. [Runtime build](build_recipient_runtime.sh)

```bash
p=proof/v3-oblivious-inference
"$p/build_recipient_runtime.sh" "$build"
python3 -B "$p/build_recipient_origin_eif.py" "$service_eif" \
  "$build/v3-recipient-origin" "$framed_client" "$balanced_gate" "$service_policy" \
  "$build/common.eif" > "$build/guest-image.json"
cmp "$build/guest-image.json" "$p/recipient-pair-fixture/guest-image.json"
```

The input service image and policy are the enrolled direct framed release. Build the unchanged client with `build.sh BUILD_DIR --direct-framed-recipient` and the gate with `build_addressed_exit.sh STAGE BUILD_DIR --balanced-receipt-gate`. The image builder checks their pinned digests, packages the exact loader and shared libraries from the release build image, and checks the resulting measurements against Nitro CLI. The bootstrap supplies guest-local `/dev`, `/proc`, `/sys`, `/run` and `/tmp`. All executable and policy files are in the measured ramdisk. [Client build](build.sh) · [Gate build](build_addressed_exit.sh) · [EIF builder](build_recipient_origin_eif.py)

The development host’s original two enclave CPUs remain assigned to the service. The example adds a second complete non-boot sibling pair on NUMA node zero, reserves memory for the 4,620 MiB service and 512 MiB recipient, and restores the original pool afterward. The collector checks for an empty starting inventory and refuses additional CPUs that are the entire affinity set of any live user task. Set `extra_cpus` to a suitable sibling pair on your host. Supply new output directories.

```bash
for selector in 0 1; do
  sudo -n python3 -B "$p/recipient_pair_host.py" "$service_eif" "$build/common.eif" \
    "$build/guest-image.json" "$build/capture-$selector" --extra-cpus "$extra_cpus" --selector "$selector"
done
```

Replay runs inside the release proof environment. Set `V3_OFFER_VERIFIER` to the pinned admitted-ordering `verify-public-offer` and `V3_RECIPIENT_VERIFIER` to the reproduced `verify-recipient-completion`. The former has SHA-256 `b30cf8d9d8a5b30f4526da75d316eb4290e55be5dc425c3a0f6b6546f13f414e`. The latter has SHA-256 `84495880bc4e011a2034bc6972eb974c0684ec455f1fd7cd45d1251b976f1fb5`. The two-arm replay requires distinct caller challenges, distinct signed service challenges and four distinct signed Nitro epochs. [Service offer verification](../../tee/nitro/examples/verify-public-offer/main.rs)

```bash
source scripts/env.sh
export RUST_MIN_STACK=67108864
cd proof/v3-oblivious-inference
python3 -B check_recipient_pair.py recipient-pair-fixture recipient-pair-fixture/guest-image.json \
  "$V3_RECIPIENT_VERIFIER" "$V3_OFFER_VERIFIER" --pair
python3 -B -m unittest test_recipient_pair
```

The receipts cover these public fixtures at successful completion. A host can interrupt or delay either enclave, observe traffic timing, or deny resources. A bound on adaptive stopping advantage still requires a justified distribution or coupling for those choices and their observed effects.


For v2, build into a separate new directory and compare the resulting guest measurements with the v2 enrollment. The dual-version verifier has SHA-256 `23142dba07e89d1915237108aed0d0bae157247341b951dbe0a15ded693a3221`. Set `V3_BOUND_RECIPIENT_VERIFIER` to this binary. The original service verifier is shared by both enrollments.

```bash
p=proof/v3-oblivious-inference
"$p/build_recipient_runtime.sh" "$bound_build" --service-bound
python3 -B "$p/build_recipient_origin_eif.py" "$service_eif" \
  "$bound_build/v3-recipient-origin" "$framed_client" "$balanced_gate" "$service_policy" \
  "$bound_build/common.eif" > "$bound_build/guest-image.json"
cmp "$bound_build/guest-image.json" "$p/recipient-pair-v2-fixture/guest-image.json"
cd "$p"
python3 -B check_recipient_pair.py recipient-pair-v2-fixture recipient-pair-v2-fixture/guest-image.json \
  "$V3_BOUND_RECIPIENT_VERIFIER" "$V3_OFFER_VERIFIER" --pair
python3 -B -m unittest test_recipient_pair
```

For a fresh single-run request, the relying party generates 32 random bytes, retains the nonce and its chosen public selector, and supplies the lowercase hex nonce to the launcher with `--challenge`. The relying party then passes its retained `--challenge` and `--selector` to `check_recipient_pair.py` with the capture and the v2 enrollment. This rejects a valid archived receipt for a different request. During a traced run, pass the same nonce to `host_task_lifecycle.py capture --challenge` so the collector and receipt identify the same request. A relying party should consume each nonce once. The challenge is public and the private slots stay inside the recipient guest.

A fresh non-debug refused run accepted a nonce generated outside the launcher. Independent replay verified the signed receipt against the retained nonce and original selector, as well as the exact Qwen service offer. Both enclaves terminated and the host restored its CPU pool and hugepages. [Retained public nonce](recipient-pair-v2-fixture/caller-challenged-refused/request.hex) · [Verified receipt](recipient-pair-v2-fixture/caller-challenged-refused/replay.json)
