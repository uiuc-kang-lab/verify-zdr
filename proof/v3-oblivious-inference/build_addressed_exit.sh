#!/usr/bin/env bash
# Build the optional decoder against the existing enrolled staged library.
set -euo pipefail
root=$(git rev-parse --show-toplevel)
stage=$(realpath "$1")
dest=$(realpath -m "$2")
mkdir -p "$dest/verified-recipient/src/bin" "$dest/output"
cp "$stage/verified-recipient/"{Cargo.toml,Cargo.lock} "$dest/verified-recipient/"
cp "$stage/verified-recipient/src/main.rs" "$dest/verified-recipient/src/"
cp "$root/proof/v3-oblivious-inference/addressed_exit.rs" "$dest/verified-recipient/src/bin/v3-addressed-exit.rs"
bin=v3-addressed-exit
if [[ $# == 3 && ( $3 == --receipt-gate || $3 == --balanced-receipt-gate ) ]]; then
    gate_options=()
    bin=v3-addressed-gate
    if [[ $3 == --balanced-receipt-gate ]]; then
        bin=v3-addressed-balanced-gate
        gate_options=(--balanced-write)
    fi
    cp "$root/proof/v3-oblivious-inference/addressed_exit.rs" "$dest/verified-recipient/src/bin/$bin.rs"
    python3 -B "$root/proof/v3-oblivious-inference/stage_sidecar_gate.py" "$dest/verified-recipient/src/bin/$bin.rs" "${gate_options[@]}"
elif [[ $# != 2 ]]; then
    echo "usage: $0 STAGE DEST [--receipt-gate | --balanced-receipt-gate]" >&2
    exit 2
fi
image=sha256:92eabc84e3b51e5aaea3ec0f8886a46b92948e7384009a706c8b370164d12c98
sudo -n docker run --rm --network none --user "$(id -u):$(id -g)" \
    -v "$root:$root:ro" -v "$stage:/build/source:ro" -v "$dest/verified-recipient:/build/source/verified-recipient:ro" \
    -v "$dest/output:/build/output" -w /build/source -e "PROOF_ROOT=$root" -e "SIDECAR_BIN=$bin" "$image" bash -ec '
        source "$PROOF_ROOT/scripts/env.sh"
        export CARGO_TARGET_DIR=/build/output/target SOURCE_DATE_EPOCH=0 CARGO_BUILD_JOBS=4
        export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS="-C target-feature=+crt-static"
        cargo build --manifest-path verified-recipient/Cargo.toml --locked --offline --release \
            --bin "$SIDECAR_BIN" --target x86_64-unknown-linux-gnu'
sha256sum "$dest/output/target/x86_64-unknown-linux-gnu/release/$bin"
if [[ $bin == v3-addressed-gate ]]; then
    python3 -B "$root/proof/v3-oblivious-inference/check_sidecar_gate.py" "$dest/output/target/x86_64-unknown-linux-gnu/release/$bin"
elif [[ $bin == v3-addressed-balanced-gate ]]; then
    python3 -B "$root/proof/v3-oblivious-inference/check_balanced_sidecar.py" "$dest/output/target/x86_64-unknown-linux-gnu/release/$bin"
fi
