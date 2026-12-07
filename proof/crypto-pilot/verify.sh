#!/usr/bin/env bash
set -euo pipefail
crypto_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)"
if [[ -z "${ZDR_VERUS:-}" ]]; then source "$crypto_root/scripts/env.sh"; fi
export RUST_MIN_STACK="${RUST_MIN_STACK:-67108864}"
crypto_build="$(mktemp -d "${TMPDIR:-/tmp}/zdr-crypto-proof.XXXXXX")"
trap 'rm -rf "$crypto_build"' EXIT
"$ZDR_VERUS" --crate-name confined_boundary --crate-type lib --no-cheating --triggers-mode silent \
    --export "$crypto_build/boundary.vir" --compile --out-dir "$crypto_build" "$crypto_root/tee/boundary/src/lib.rs"
"$ZDR_VERUS" --crate-name receipt_reduction --crate-type lib --no-cheating --triggers-mode silent \
    --import "confined_boundary=$crypto_build/boundary.vir" \
    --extern "confined_boundary=$crypto_build/libconfined_boundary.rlib" \
    --compile --out-dir "$crypto_build" "$crypto_root/proof/crypto-pilot/src/lib.rs" "$@"
