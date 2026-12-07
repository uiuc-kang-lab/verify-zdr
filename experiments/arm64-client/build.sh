#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 3 ]]; then
    echo "Usage: $0 SOURCE_CHECKOUT MUSL_SYSROOT NEW_WORK_DIRECTORY" >&2
    exit 2
fi
root=$(git -C "$1" rev-parse --show-toplevel)
export ZDR_CLIENT_SYSROOT
ZDR_CLIENT_SYSROOT=$(realpath -e "$2")
mkdir -- "$3"
work=$(cd -- "$3" && pwd -P)
export ZDR_CLIENT_CLANG
ZDR_CLIENT_CLANG=$(command -v "${CLANG:-clang}")
test -d "$ZDR_CLIENT_SYSROOT/usr/include/aarch64-linux-musl"
mkdir "$work/kernel-include"
for name in asm asm-generic linux; do
    case "$name" in
        asm) include=/usr/include/aarch64-linux-gnu/asm ;;
        *) include=/usr/include/$name ;;
    esac
    test -d "$include"
    ln -s "$include" "$work/kernel-include/$name"
done
cat > "$work/arm64-cc" <<'CC'
#!/usr/bin/env sh
exec "$ZDR_CLIENT_CLANG" --target=aarch64-unknown-linux-musl --sysroot="$ZDR_CLIENT_SYSROOT" \
    -isystem "$ZDR_CLIENT_SYSROOT/usr/include/aarch64-linux-musl" -isystem "$ZDR_CLIENT_WORK/kernel-include" \
    "-ffile-prefix-map=$ZDR_CLIENT_WORK=/build" "-ffile-prefix-map=$CARGO_TARGET_DIR=/build/target" "$@"
CC
chmod +x "$work/arm64-cc"
cd "$root"
source scripts/env.sh
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$work/target}" ZDR_CLIENT_WORK="$work"
export CC_aarch64_unknown_linux_musl="$work/arm64-cc" AR_aarch64_unknown_linux_musl=ar RANLIB_aarch64_unknown_linux_musl=ranlib
export CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER
CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER="$(rustc --print sysroot)/lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-lld"
export CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_RUSTFLAGS="--remap-path-prefix=$root=/src --remap-path-prefix=$CARGO_HOME=/cargo --remap-path-prefix=$CARGO_TARGET_DIR=/target"
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-2}" SOURCE_DATE_EPOCH=0
unset OPENSSL_NO_VENDOR
cargo build --manifest-path tee/Cargo.toml --release --offline --locked --target aarch64-unknown-linux-musl \
    -p confined-nitro --no-default-features --features client --bin nitro-client
