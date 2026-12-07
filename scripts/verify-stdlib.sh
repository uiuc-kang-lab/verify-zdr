#!/usr/bin/env bash
# Export only the audited missing standard-library specifications. This crate
# contains assumptions, not verified tokenizer implementation; see proof/stdlib.
set -euo pipefail
stdlib_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
if [[ -z "${ZDR_VERUS:-}" ]]; then source "$stdlib_root/scripts/env.sh"; fi
stdlib_output="${1:?usage: verify-stdlib.sh OUTPUT_DIRECTORY}"
mkdir -p "$stdlib_output"
stdlib_output="$(cd "$stdlib_output" && pwd)"
"$ZDR_VERUS" --crate-name tokenizer_std_specs --crate-type lib --triggers-mode silent \
    --export "$stdlib_output/std.vir" --compile --out-dir "$stdlib_output" \
    "$stdlib_root/proof/stdlib/src/lib.rs"
