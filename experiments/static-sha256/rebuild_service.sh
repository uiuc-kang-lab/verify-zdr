#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 3 && ( $# != 4 || ${4-} != --framing-revision ) ]]; then
    echo "Usage: $0 SOURCE_REVISION ORIGINAL_PROOF_ELF NEW_WORK_DIRECTORY [--framing-revision]" >&2
    exit 2
fi
here=$(cd -- "$(dirname -- "$0")" && pwd -P)
root=$(git -C "$here" rev-parse --show-toplevel)
revision=$(git -C "$root" rev-parse --verify --end-of-options "$1^{commit}")
reference=$(realpath -e -- "$2")
mkdir -- "$3"
work=$(cd -- "$3" && pwd -P)
mkdir "$work/source"
git -C "$root" archive "$revision" | tar -x -C "$work/source"
git -C "$work/source" init -q
git -C "$work/source" apply "$here/candidate.patch"
git -C "$work/source" add --force -- .
git -C "$work/source" write-tree > "$work/patched-source-tree.txt"
ln -s "$root/.tools" "$work/source/.tools"
source "$root/scripts/env.sh"
sysroot=$(rustc --print sysroot)
host=$(rustc -vV | sed -n 's/^host: //p')
bindir="$sysroot/lib/rustlib/$host/bin"
export CARGO_TARGET_DIR="$work/target"
export CC_aarch64_unknown_linux_musl="${CC_aarch64_unknown_linux_musl:-clang}"
export CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER="$bindir/rust-lld"
export RUSTC_WRAPPER="$here/profile_rustc.py"
export ZDR_PROFILE_SOURCE="$work/source"
target=aarch64-unknown-linux-musl
cd "$work/source"
printf '%s\n' "$revision" > "$work/source-revision.txt"
rustc -vV > "$work/rustc.txt"
"$CC_aarch64_unknown_linux_musl" --version > "$work/cc.txt"
cargo build --manifest-path tee/Cargo.toml --offline --locked --release --target "$target" \
    -p confined-nitro --no-default-features --features service --bin nitro-service > "$work/build.log" 2>&1
git -C "$work/source" diff-files --quiet --
export LD_LIBRARY_PATH="$sysroot/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
python3 "$here/check_service_profile.py" "$reference" "$CARGO_TARGET_DIR/$target/release/nitro-service" \
    --objcopy "$bindir/rust-objcopy" --output "$work/binding" "${@:4}"
