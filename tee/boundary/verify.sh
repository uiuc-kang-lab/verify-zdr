#!/usr/bin/env bash
set -euo pipefail
BOUNDARY_ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
if [[ -z "${ZDR_VERUS:-}" ]]; then
    source "$BOUNDARY_ROOT/../../scripts/env.sh"
fi
if [[ ! -x "$ZDR_VERUS" ]]; then
    printf 'Verifier missing; run scripts/bootstrap.sh or export ZDR_VERUS.\n' >&2
    exit 1
fi
exec "$ZDR_VERUS" --crate-type lib --no-cheating "$BOUNDARY_ROOT/src/lib.rs" "$@"
