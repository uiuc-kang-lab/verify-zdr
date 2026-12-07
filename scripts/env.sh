#!/usr/bin/env bash
# Source this file from Bash to select the workspace-local toolchain.
ZDR_ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
export ZDR_ROOT
export CARGO_HOME="$ZDR_ROOT/.tools/cargo"
export RUSTUP_HOME="$ZDR_ROOT/.tools/rustup"
export RUSTUP_TOOLCHAIN=1.100.0
export PATH="$CARGO_HOME/bin:$PATH"

case "$(uname -s):$(uname -m)" in
    Darwin:arm64) ZDR_VERUS_PLATFORM=arm64-macos ;;
    Darwin:x86_64) ZDR_VERUS_PLATFORM=x86-macos ;;
    Linux:aarch64|Linux:arm64) ZDR_VERUS_PLATFORM=arm64-linux ;;
    Linux:x86_64) ZDR_VERUS_PLATFORM=x86-linux ;;
    *) printf 'Unsupported verifier host: %s:%s\n' "$(uname -s)" "$(uname -m)" >&2; return 1 2>/dev/null || exit 1 ;;
esac
export ZDR_VERUS_PLATFORM
export ZDR_VERUS="$ZDR_ROOT/.tools/verus/verus-$ZDR_VERUS_PLATFORM/verus"
