#!/usr/bin/env bash
# Compile the static service twice (historical control and joined candidate) from one staged stack-wire source.
set -euo pipefail
if [[ $# != 2 ]]; then
    echo 'usage: build_joined_service.sh STACK_WIRE_SOURCE NEW_OUTPUT' >&2
    exit 2
fi
here=$(cd -- "$(dirname -- "$0")" && pwd)
repo=$(git -C "$here" rev-parse --show-toplevel)
stage=$(realpath "$1")
mkdir -- "$2"
out=$(cd -- "$2" && pwd)
cp -a -- "$stage" "$out/source"
python3 -B "$here/stage_joined_service.py" "$out/source/tee"
engine=(docker)
if [[ $(id -u) != 0 ]]; then engine=(sudo -n docker); fi
for flavor in baseline joined; do
    src=$stage
    if [[ "$flavor" == joined ]]; then src=$out/source; fi
    mkdir "$out/$flavor"
    "${engine[@]}" run --rm --network none --user "$(id -u):$(id -g)" \
        -v "$repo:$repo:ro" -v "$src:/build/source:ro" -v "$out/$flavor:/build/output" \
        -w /build/source -e "PROOF_ROOT=$repo" sha256:92eabc84e3b51e5aaea3ec0f8886a46b92948e7384009a706c8b370164d12c98 bash -ec '
        source "$PROOF_ROOT/scripts/env.sh"
        export CARGO_TARGET_DIR=/build/output/target SOURCE_DATE_EPOCH=0 CARGO_BUILD_JOBS=4 CC_x86_64_unknown_linux_musl=cc
        cargo build --manifest-path tee/Cargo.toml --locked --offline --release --target x86_64-unknown-linux-musl \
            -p confined-nitro --no-default-features --features service --bin nitro-service
        cp /build/output/target/x86_64-unknown-linux-musl/release/nitro-service /build/output/nitro-service'
done
(cd "$out" && sha256sum -c - <<'PINS'
926eb519e4918aab47768c5ee2e7410d6b558520e39e2ef763cbc3a8a15c8e03  baseline/nitro-service
616222bbfee578595026e70ece9a5c618a9ac12c762ac85309f0dcbbbf66000d  joined/nitro-service
PINS
)
python3 -B "$here/check_joined_service_elf.py" "$out/joined/nitro-service" > "$out/native-order.json"
