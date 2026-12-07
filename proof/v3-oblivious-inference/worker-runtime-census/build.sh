#!/usr/bin/env bash
set -euo pipefail
: "${1:?usage: build.sh NEW_DIRECTORY}"
root=$(cd "$(dirname "$0")/../../.." && pwd)
mkdir -- "$1"
out=$(cd "$1" && pwd)
cd "$root"
python3 -B proof/v3-oblivious-inference/worker-runtime-census/stage_worker_runtime.py "$out"
engine=(docker)
if [[ $(id -u) != 0 ]]; then engine=(sudo -n docker); fi
pinned=sha256:92eabc84e3b51e5aaea3ec0f8886a46b92948e7384009a706c8b370164d12c98
mount=/home/ssm-user/fv-zdr
"${engine[@]}" run --rm --network none --user "$(id -u):$(id -g)" -w "$mount" \
    -v "$root:$mount:ro" -v "$out:/build" \
    -v "$out/preauth-census.rs:$mount/tee/nitro/examples/preauth-census.rs:ro" \
    -v "$out/probe.c:$mount/proof/v3-oblivious-inference/preauth-census/probe.c:ro" \
    "$pinned" bash -ec '
    source scripts/env.sh
    export CARGO_TARGET_DIR=/build/target CARGO_BUILD_JOBS=12 SOURCE_DATE_EPOCH=1
    cd tee
    cargo build --offline --locked --release -p confined-nitro --example preauth-census
    cargo test --offline --locked --release -p confined-nitro --example preauth-census
    cp /build/target/release/examples/preauth-census /build/guest
    cd ..
    export OPENSSL_PREFIX=/build/target/release/build/openssl-sys/f9445188cff73c98/out/openssl-build/install
    bash proof/v3-oblivious-inference/preauth-census/build.sh /build/helper'
sha256sum "$out/guest" "$out/helper"
