#!/usr/bin/env bash
# Local software evidence. A candidate receipt is not production approval.
set -euo pipefail
security_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$security_root"
if [[ -z "${ZDR_VERUS:-}" ]]; then
    source scripts/env.sh
fi
exec python3 tee/release/gate.py check "$@"
