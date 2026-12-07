#!/usr/bin/env bash
# Build a static native client with the measured service's padded source overlay.
set -euo pipefail
root=$(git rev-parse --show-toplevel)
dest=$(realpath -m "$1")
mkdir "$dest"
python3 -B "$root/proof/padded-x86-nitro/stage.py" "$dest/source"
mkdir "$dest/output"
image=sha256:92eabc84e3b51e5aaea3ec0f8886a46b92948e7384009a706c8b370164d12c98
sudo -n docker run --rm --network none --user "$(id -u):$(id -g)" \
    -v "$root:$root:ro" -v "$dest/source:/build/source:ro" -v "$dest/output:/build/output" \
    -e "PROOF_ROOT=$root" -w /build/source "$image" bash -ec '
        source "$PROOF_ROOT/scripts/env.sh"
        export CARGO_TARGET_DIR=/build/output/target SOURCE_DATE_EPOCH=0 CARGO_BUILD_JOBS=4
        export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS="-C target-feature=+crt-static"
        cargo build --manifest-path tee/Cargo.toml --target x86_64-unknown-linux-gnu --locked --offline \
            --release -p confined-nitro --no-default-features --features client --bin nitro-client'
client="$dest/output/target/x86_64-unknown-linux-gnu/release/nitro-client"
readelf -h "$client" | rg 'Machine:.*X86-64'
if readelf -lW "$client" | rg 'INTERP'; then exit 1; fi
if readelf -dW "$client" | rg 'NEEDED'; then exit 1; fi
sha256sum "$client"
