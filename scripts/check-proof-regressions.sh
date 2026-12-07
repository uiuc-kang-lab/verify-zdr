#!/usr/bin/env bash
set -euo pipefail
source "$(dirname -- "${BASH_SOURCE[0]}")/env.sh"
# The default crate includes the generated immutable RoPE initializer.
export RUST_MIN_STACK="${RUST_MIN_STACK:-67108864}"
exec python3 "$ZDR_ROOT/scripts/check-proof-regressions.py"
