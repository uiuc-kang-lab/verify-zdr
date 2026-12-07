#!/usr/bin/env bash
# Verify/export dependencies, then check the concrete cross-crate producer.
# Each imported contract is checked from the exact current production source.
set -euo pipefail
producer_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)"
if [[ -z "${ZDR_VERUS:-}" ]]; then
    source "$producer_root/scripts/env.sh"
fi
export RUST_MIN_STACK="${RUST_MIN_STACK:-67108864}"
producer_proofs="$(mktemp -d "${TMPDIR:-/tmp}/zdr-producer-proof.XXXXXX")"
trap 'rm -rf "$producer_proofs"' EXIT
cd "$producer_root"
bash scripts/verify-stdlib.sh "$producer_proofs"
"$ZDR_VERUS" --crate-name confined_inference --crate-type lib --no-cheating \
    --cfg 'feature="decoder"' --cfg 'feature="tokenizer"' --triggers-mode silent \
    --import "tokenizer_std_specs=$producer_proofs/std.vir" \
    --extern "tokenizer_std_specs=$producer_proofs/libtokenizer_std_specs.rlib" \
    -L "dependency=$producer_proofs" \
    --export "$producer_proofs/inference.vir" --compile --out-dir "$producer_proofs" src/lib.rs
"$ZDR_VERUS" --crate-name confined_boundary --crate-type lib --no-cheating --triggers-mode silent \
    --export "$producer_proofs/boundary.vir" --compile --out-dir "$producer_proofs" tee/boundary/src/lib.rs
"$ZDR_VERUS" --crate-name confined_producer --crate-type lib --no-cheating --triggers-mode silent \
    --import "tokenizer_std_specs=$producer_proofs/std.vir" \
    --extern "tokenizer_std_specs=$producer_proofs/libtokenizer_std_specs.rlib" \
    -L "dependency=$producer_proofs" \
    --import "confined_inference=$producer_proofs/inference.vir" \
    --extern "confined_inference=$producer_proofs/libconfined_inference.rlib" \
    --import "confined_boundary=$producer_proofs/boundary.vir" \
    --extern "confined_boundary=$producer_proofs/libconfined_boundary.rlib" \
    --compile --out-dir "$producer_proofs" tee/producer/src/lib.rs "$@"
