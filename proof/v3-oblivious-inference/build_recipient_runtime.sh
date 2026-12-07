#!/usr/bin/env bash
# Reproduce the GNU release binaries for the selected enrolled guest.
set -euo pipefail
if [[ $# -lt 1 || $# -gt 2 || (${2:-} != "" && $2 != "--service-bound") ]]; then
    echo 'usage: build_recipient_runtime.sh NEW_DIRECTORY [--service-bound]' >&2
    exit 2
fi
repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
mkdir -- "$1"
output=$(cd -- "$1" && pwd)
source_dir=$(mktemp -d)
trap 'rm -rf -- "$source_dir"' EXIT
if [[ ${2:-} == "--service-bound" ]]; then
    revision=28234bf8e81c4934102be8494d12bd78b9201c98
    enrollment="$repo/proof/v3-oblivious-inference/recipient-pair-v2-fixture/guest-image.json"
    origin_hash=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["components"]["/usr/bin/v3-recipient-origin"]["sha256"])' "$enrollment")
    verifier_hash=23142dba07e89d1915237108aed0d0bae157247341b951dbe0a15ded693a3221
else
    revision=c98c3f0b834e7904bf30164912590d27b8280fab
    origin_hash=f283502893eaf3073a21eb1089b4b47d5cfe2c04ffeace2e8c0fa4ca24eece9b
    verifier_hash=84495880bc4e011a2034bc6972eb974c0684ec455f1fd7cd45d1251b976f1fb5
fi
git -C "${ZDR_HISTORICAL_SOURCE:-$repo}" archive "$revision" Cargo.toml Cargo.lock examples src tee scripts/env.sh | tar -xf - -C "$source_dir"
mkdir "$source_dir/.tools"
image=sha256:92eabc84e3b51e5aaea3ec0f8886a46b92948e7384009a706c8b370164d12c98
mount=/home/ssm-user/fv-zdr
engine=(docker)
if [[ $(id -u) != 0 ]]; then engine=(sudo -n docker); fi
"${engine[@]}" run --rm --network none --user "$(id -u):$(id -g)" \
    -v "$source_dir:$mount:ro" -v "$repo/.tools:$mount/.tools:ro" -w "$mount" -v "$output:/build" "$image" bash -ec '
    source scripts/env.sh
    export CARGO_TARGET_DIR=/build/target CARGO_BUILD_JOBS=12 SOURCE_DATE_EPOCH=1
    cd tee
    cargo build --offline --locked --release -p confined-nitro --bin v3-recipient-origin
    cargo build --offline --locked --release -p confined-nitro --example verify-recipient-completion
    cp /build/target/release/v3-recipient-origin /build/
    cp /build/target/release/examples/verify-recipient-completion /build/
'
(cd "$output" && sha256sum --check <<EOF
$origin_hash  v3-recipient-origin
$verifier_hash  verify-recipient-completion
EOF
)
