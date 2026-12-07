#!/usr/bin/env bash
set -euo pipefail
source "$(dirname -- "${BASH_SOURCE[0]}")/env.sh"
if [[ ! -x "$ZDR_VERUS" ]]; then
    printf 'Run scripts/bootstrap.sh first.\n' >&2
    exit 1
fi
# The generated immutable RoPE initializer needs a larger verifier thread stack.
export RUST_MIN_STACK="${RUST_MIN_STACK:-67108864}"
cd "$ZDR_ROOT"
# The production decoder must participate in the default gate; otherwise its
# feature-gated kernels and orchestration would silently be left unverified.
stdlib_proofs="$(mktemp -d "${TMPDIR:-/tmp}/zdr-stdlib-proof.XXXXXX")"
trap 'rm -rf "$stdlib_proofs"' EXIT
bash scripts/verify-stdlib.sh "$stdlib_proofs"
"$ZDR_VERUS" --crate-type lib --no-cheating --cfg 'feature="decoder"' --cfg 'feature="tokenizer"' --import "tokenizer_std_specs=$stdlib_proofs/std.vir" \
    --extern "tokenizer_std_specs=$stdlib_proofs/libtokenizer_std_specs.rlib" \
    -L "dependency=$stdlib_proofs" src/lib.rs "$@"
