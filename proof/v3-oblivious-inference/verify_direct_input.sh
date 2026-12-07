#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
source scripts/env.sh
exports=$(realpath "$1")
shift
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
d=proof/v3-oblivious-inference
python3 -B "$d/stage_shared_client.py" "$work/source" "$work/genuine" --contiguous-request --direct-input "$@"
cp "$work/source/tee/boundary/src/template_reader.rs" "$d/in_place_read_proof.rs" "$work/source/src/"
cfg=()
if [[ -f "$work/source/src/rejection_padding.rs" ]]; then cfg=(--cfg pad_rejections); fi
if [[ -f "$work/source/src/canonical_input.rs" ]]; then cfg+=(--cfg canonical_input); fi
"$ZDR_VERUS" "${cfg[@]}" --edition=2021 --crate-type lib --no-cheating --triggers-mode silent \
    --import "tokenizer_std_specs=$exports/std.vir" --extern "tokenizer_std_specs=$exports/libtokenizer_std_specs.rlib" \
    --import "confined_inference=$exports/inference.vir" --extern "confined_inference=$exports/libconfined_inference.rlib" \
    --import "confined_boundary=$exports/boundary.vir" --extern "confined_boundary=$exports/libconfined_boundary.rlib" \
    -L "dependency=$exports" "$work/source/src/in_place_read_proof.rs"

if [[ -f "$work/source/src/fixed_utf8.rs" ]]; then
    vlib=$(dirname "$ZDR_VERUS")
    cp "$d/check_fixed_utf8.rs" "$work/source/src/"
    rustc --edition=2021 -O --extern "vstd=$vlib/libvstd.rlib" -L "dependency=$vlib" \
        "$work/source/src/check_fixed_utf8.rs" -o "$work/check-fixed-utf8"
    "$work/check-fixed-utf8"
fi
