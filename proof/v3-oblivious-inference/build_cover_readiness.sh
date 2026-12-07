#!/usr/bin/env bash
# Build and test a separate cover-readiness client from a staged direct-frame baseline.
set -euo pipefail
if [[ $# -lt 2 || $# -gt 3 || (${3:-} != "" && ${3:-} != "--stack-response-wire") ]]; then
    echo "Usage: $0 DIRECT_FRAME_BUILD NEW_CANDIDATE_DIRECTORY [--stack-response-wire]" >&2
    exit 2
fi
root=$(git rev-parse --show-toplevel)
baseline=$(realpath "$1")
dest=$(realpath -m "$2")
tools="$root/proof/v3-oblivious-inference"
release=output/target/x86_64-unknown-linux-gnu/release
pin=f9550dd6511e341c7745272b60d0467ba2779dbeb10ab2cd2663ff69d57933be
image=sha256:92eabc84e3b51e5aaea3ec0f8886a46b92948e7384009a706c8b370164d12c98
(cd "$baseline" && echo "$pin  $release/nitro-framed-client" | sha256sum -c -)
mkdir -m 700 "$dest"
cp -a "$baseline/source" "$dest/source"
mkdir -p "$dest/$release"
cp "$baseline/$release/v3-addressed-gate" "$dest/$release/"
python3 -B "$tools/stage_cover_readiness.py" "$dest/source"
candidate=e684dad6e6d4a07ad3f9f87b665b73504f626016eddf8dbd6722f9412fc3dc59
if [[ ${3:-} == "--stack-response-wire" ]]; then
    python3 -B "$tools/stage_stack_response_wire.py" "$dest/source"
    candidate=e52a72f9f0a572912ed277af77e65d483f1c9a28e3665eeba88612e05c75cf43
fi
sudo -n docker run --rm --network none --user "$(id -u):$(id -g)" -v "$root:$root:ro" \
    -v "$dest/source:/build/source:ro" -v "$dest/output:/build/output" -w /build/source \
    -e "PROOF_ROOT=$root" "$image" bash -ec '
        source "$PROOF_ROOT/scripts/env.sh"
        export CARGO_TARGET_DIR=/build/output/target SOURCE_DATE_EPOCH=0 CARGO_BUILD_JOBS=4
        export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS="-C target-feature=+crt-static"
        export V3_TEST_RECEIPT_GATE=$CARGO_TARGET_DIR/x86_64-unknown-linux-gnu/release/v3-addressed-gate
        args=(--manifest-path tee/Cargo.toml --locked --offline --release --target x86_64-unknown-linux-gnu
              -p confined-nitro --no-default-features --features client --bin nitro-framed-client)
        cargo build "${args[@]}"
        cargo test "${args[@]}"
    '
(cd "$dest" && echo "$candidate  $release/nitro-framed-client" | sha256sum -c -)
