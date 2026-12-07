#!/usr/bin/env bash
set -euo pipefail

here=$(cd -- "$(dirname -- "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
base=3e0d1b273e13c2bdf89dd61f09420a4d40e2971e
if [[ $# == 0 ]]; then
    out=$(mktemp -d "${TMPDIR:-/tmp}/zdr-static-sha256.XXXXXX")
elif [[ $# == 2 && $1 == --work-dir ]]; then
    mkdir -- "$2"
    out=$(cd -- "$2" && pwd -P)
else
    echo "Usage: $0 [--work-dir NEW_DIRECTORY]" >&2
    exit 2
fi
echo "Builds, logs and patched source: $out"
mkdir "$out/source"
git -C "$root" archive "$base" | tar -x -C "$out/source"
git -C "$out/source" init -q
ln -s "$root/.tools" "$out/source/.tools"
source "$root/scripts/env.sh"

cd "$out/source"
target=aarch64-unknown-linux-musl
host=$(rustc -vV | sed -n 's/^host: //p')
export CARGO_TARGET_DIR="$out/target"
export CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER="$(rustc --print sysroot)/lib/rustlib/$host/bin/rust-lld"
export CC_aarch64_unknown_linux_musl="${CC_aarch64_unknown_linux_musl:-clang}"
build_service() {
    local label=$1
    cargo build --manifest-path tee/Cargo.toml --release --offline --locked --target "$target" \
        -p confined-nitro --no-default-features --features service --bin nitro-service \
        >"$out/$label-build.log" 2>&1
    cp "$CARGO_TARGET_DIR/$target/release/nitro-service" "$out/$label.elf"
}

build_service baseline
git apply "$here/candidate.patch"
build_service candidate
python3 "$here/inspect.py" "$out/baseline.elf" "$out/candidate.elf" | tee "$out/inspection.txt"

tests=(--manifest-path tee/Cargo.toml --release --offline --locked -p confined-tee
       --test static_sha256 --test channel --test crypto_erasure)
cargo test "${tests[@]}" 2>&1 | tee "$out/host-tests.log"
if [[ "$host" == "$target" || -n "${CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_RUNNER:-}" ]]; then
    cargo test "${tests[@]}" --target "$target" 2>&1 | tee "$out/arm-tests.log"
fi
