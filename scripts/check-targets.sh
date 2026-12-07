#!/usr/bin/env bash
# Compilation checks only: these do not prove target compiler/hardware behavior.
set -euo pipefail
source "$(dirname -- "${BASH_SOURCE[0]}")/env.sh"
cd "$ZDR_ROOT"

if [[ "$#" -eq 0 ]]; then
    set -- x86_64-unknown-linux-gnu aarch64-unknown-linux-gnu
fi
installed_targets="$(rustup target list --installed --toolchain "$RUSTUP_TOOLCHAIN")"
for target in "$@"; do
    if ! printf '%s\n' "$installed_targets" | grep -Fxq "$target"; then
        printf 'Missing target %s. From Bash, run:\n' "$target" >&2
        printf '  source scripts/env.sh\n  rustup target add --toolchain %s %s\n' "$RUSTUP_TOOLCHAIN" "$target" >&2
        exit 1
    fi
    cargo build --offline --locked --release --features decoder,tokenizer --lib --target "$target"
done
