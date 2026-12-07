# Nitro guest instruction-counter diagnostic

This guest uses the enrolled service's boot kernel and bootstrap. Its diagnostic executable requests a pinned user-mode hardware instruction counter, first for its own Linux task and then for its assigned CPU. A successful counter open permits a short and a long public loop. The public reply contains 17 big-endian 64-bit words followed by a length-prefixed AWS Nitro attestation document. The document authenticates the caller challenge and those 136 report bytes. Each counter readout contains the retired instructions, time enabled and time running. The stage and errno fields identify an unsuccessful operation. [Diagnostic guest](../../../tee/nitro/examples/guest-instruction-counter.rs) · [Enrollment](guest-image.json) · [Public replay](replay.json)

On this non-debug hardware run, CPUID leaf 0x0a returned zero in EAX. Both calls to `perf_event_open` failed with errno 2 (`ENOENT`) on the first request. The zero-filled count slots represent unavailable measurements. This result identifies a limit on guest PMU evidence on this platform and kernel. The probe used an independent diagnostic enclave on the preallocated CPU pair, and teardown restored all four free 1-GiB pages. [Signed response](run/reply.bin) · [Verified result](replay.json)

## Reproduce the probe

The qualified executable has SHA-256 `7a6162ffc5b573b178dcefad985d5765d6d4dd510c8c00865aff557308117dda`. Its release and verifier are the same executable. With the checked-out repository's offline tools, the following clean build reproduced the enrolled binary.

```bash
src=$(mktemp -d)
build=$(mktemp -d)
repo=$PWD
mount=/home/ssm-user/fv-zdr
image=sha256:92eabc84e3b51e5aaea3ec0f8886a46b92948e7384009a706c8b370164d12c98
git -C "${ZDR_HISTORICAL_SOURCE:-$repo}" archive 899cf67f54673f702ce2d45a06761accde18e4ad \
  Cargo.toml Cargo.lock examples src tee scripts/env.sh | tar -xf - -C "$src"
mkdir "$src/.tools"
sudo -n docker run --rm --network none --user "$(id -u):$(id -g)" \
  -v "$src:$mount:ro" -v "$repo/.tools:$mount/.tools:ro" -v "$build:/build" -w "$mount" "$image" \
  bash -ec 'source scripts/env.sh
    export CARGO_TARGET_DIR=/build/target CARGO_BUILD_JOBS=12 SOURCE_DATE_EPOCH=1
    cd tee
    cargo build --offline --locked --release -p confined-nitro --example guest-instruction-counter'
probe="$build/target/release/examples/guest-instruction-counter"
```

From the repository root, set the service image, enrolled framed client and gate, and associated policy to the artifacts used for the service-bound recipient. The independent image builder checks their digests and resulting Nitro measurements. The launch wrapper uses one existing reserved core and one preallocated 1-GiB hugepage. It records the Nitro CLI launch and checks the CPU and hugepage states after teardown. [Recipient build inputs](../recipient-pair.md) · [Launch record](launch.json) · [Host resource record](host.json)

```bash
p=proof/v3-oblivious-inference
python3 -B "$p/build_recipient_origin_eif.py" "$service_eif" "$probe" \
  "$framed_client" "$balanced_gate" "$service_policy" "$build/probe.eif" > "$build/guest-image.json"
cmp "$p/guest-counter-fixture/guest-image.json" "$build/guest-image.json"
sudo -n python3 -B "$p/run_guest_counter_probe.py" "$build/probe.eif" "$build/capture"
```

Replay the archived hardware result in the release image. The tests verify the original report and reject eight substitutions in challenge, verification time, module ID, CID, PCR, signed report bytes, signature and response length.

```bash
sudo -n docker run --rm --network none -v "$repo:$repo:ro" -w "$repo/$p" \
  -v "$probe:/verify:ro" -e V3_GUEST_COUNTER_VERIFIER=/verify "$image" bash -ec '
    python3 -B guest_counter_probe.py verify guest-counter-fixture/run \
      guest-counter-fixture/guest-image.json guest-counter-fixture/launch.json /verify
    python3 -B -m unittest test_guest_counter_probe_fixture'
```
