#!/usr/bin/env bash
# Build an opt-in origin and its independently run relying-party client.
set -euo pipefail
if [[ $# != 1 ]]; then
    echo 'usage: build_private_completion.sh NEW_OUTPUT_DIRECTORY' >&2
    exit 2
fi
here=$(cd -- "$(dirname -- "$0")" && pwd)
repo=$(git -C "$here" rev-parse --show-toplevel)
mkdir -- "$1"
out=$(cd -- "$1" && pwd)
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
base=581080c0
git -C "${ZDR_HISTORICAL_SOURCE:-$repo}" archive "$base" Cargo.toml Cargo.lock src tee examples scripts/env.sh |
    tar -xf - -C "$stage"
python3 -B "$here/stage_private_completion.py" "$stage"
mkdir "$stage/.tools"
image=sha256:92eabc84e3b51e5aaea3ec0f8886a46b92948e7384009a706c8b370164d12c98
mount=/home/ssm-user/fv-zdr
engine=(docker)
if [[ $(id -u) != 0 ]]; then engine=(sudo -n docker); fi
"${engine[@]}" run --rm --network none --user "$(id -u):$(id -g)" \
    -v "$stage:$mount:ro" -v "$repo/.tools:$mount/.tools:ro" -v "$out:/build" -w "$mount" "$image" bash -ec '
    source scripts/env.sh
    cd tee
    export CARGO_TARGET_DIR=/build/target CARGO_BUILD_JOBS=8 SOURCE_DATE_EPOCH=1
    cargo test --offline --locked --release -p confined-nitro --test private_completion
    cargo build --offline --locked --release -p confined-nitro --bin v3-recipient-origin --example private-ingress-client --example verify-private-ingress --example verify-recipient-completion
    cp /build/target/release/v3-recipient-origin /build/private-ingress-origin
    cp /build/target/release/examples/private-ingress-client /build/private-ingress-client
    cp /build/target/release/examples/verify-private-ingress /build/verify-private-ingress
    cp /build/target/release/examples/verify-recipient-completion /build/verify-private-completion
    cd /build
    sha256sum private-ingress-origin private-ingress-client verify-private-ingress
'
python3 -B "$here/check_private_completion_order.py" "$out/private-ingress-origin" --release-build "$out"
python3 -B "$here/check_receipt_byte_order.py" "$stage" "$out/private-ingress-origin" > "$out/receipt-byte-source-order.json"
python3 -B "$here/check_late_caller_order.py" "$stage" "$out/private-ingress-client" > "$out/late-caller-order.json"
