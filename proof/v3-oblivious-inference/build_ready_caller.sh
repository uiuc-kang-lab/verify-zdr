#!/usr/bin/env bash
# Reproduce the distinct prepared caller; service, origin and verifiers keep their enrollment.
set -euo pipefail
reserved=0
if [[ ${1-} == --reserve-before-opening ]]; then reserved=1; shift; fi
if [[ $# != 1 ]]; then
    echo 'usage: build_ready_caller.sh [--reserve-before-opening] NEW_OUTPUT_DIRECTORY' >&2
    exit 2
fi
here=$(cd -- "$(dirname -- "$0")" && pwd)
repo=$(git -C "$here" rev-parse --show-toplevel)
mkdir -- "$1"
out=$(cd -- "$1" && pwd)
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
git -C "${ZDR_HISTORICAL_SOURCE:-$repo}" archive 581080c0 Cargo.toml Cargo.lock src tee examples scripts/env.sh |
    tar -xf - -C "$stage"
python3 -B "$here/stage_private_completion.py" "$stage"
python3 -B "$here/stage_ready_caller.py" "$stage"
if ((reserved)); then python3 -B "$here/stage_reserved_caller.py" "$stage"; fi
cp "$here/test_ready_caller_probe.rs" "$stage/tee/nitro/examples/private-ready-control-probe.rs"
mkdir "$stage/.tools"
image=sha256:92eabc84e3b51e5aaea3ec0f8886a46b92948e7384009a706c8b370164d12c98
mount=/home/ssm-user/fv-zdr
engine=(docker)
if [[ $(id -u) != 0 ]]; then engine=(sudo -n docker); fi
"${engine[@]}" run --rm --network none --user "$(id -u):$(id -g)" \
    -e "RESERVED_CALLER=$reserved" -v "$stage:$mount:ro" -v "$repo/.tools:$mount/.tools:ro" -v "$out:/build" -v "$here:/checks:ro" -w "$mount" "$image" bash -ec '
    source scripts/env.sh
    cd tee
    export CARGO_TARGET_DIR=/build/target CARGO_BUILD_JOBS=4 SOURCE_DATE_EPOCH=1
    cargo build --offline --locked --release -p confined-nitro --example private-ingress-client --example private-ready-control-probe
    if [[ $RESERVED_CALLER == 1 ]]; then
        cargo test --offline --locked --release -p confined-nitro --test private_completion
    fi
    cp /build/target/release/examples/private-ingress-client /build/private-ingress-client
    cd /checks
    V3_READY_CALLER_PROBE=/build/target/release/examples/private-ready-control-probe python3 -B -m unittest test_caller_ready_control
'
if ((reserved)); then
    python3 -B "$here/check_reserved_caller.py" "$out/private-ingress-client" > "$out/reserved-caller.json"
    exit
fi
python3 -B "$here/check_ready_caller_order.py" "$stage" "$out/private-ingress-client" > "$out/ready-caller-order.json"
