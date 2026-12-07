#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
source scripts/env.sh
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
d=proof/v3-oblivious-inference
python3 -B "$d/stage_shared_client.py" "$work/source" "$work/genuine" --contiguous-receipt
"$ZDR_VERUS" --edition=2021 --crate-name confined_boundary --crate-type lib --no-cheating \
    --compile --triggers-mode silent --num-threads 4 --out-dir "$work" \
    --export "$work/boundary.vir" "$work/source/tee/boundary/src/lib.rs"
vlib=$(dirname "$ZDR_VERUS")
rustc --edition=2021 --crate-name confined_boundary --crate-type lib --extern "vstd=$vlib/libvstd.rlib" \
    -L "dependency=$vlib" "$work/source/tee/boundary/src/lib.rs" -o "$work/libreceipt_boundary.rlib"
rustc --edition=2021 --extern "vstd=$vlib/libvstd.rlib" -L "dependency=$vlib" \
    --extern "confined_boundary=$work/libreceipt_boundary.rlib" -L "dependency=$work" \
    "$d/check_contiguous_receipt.rs" -o "$work/check-receipt"
"$work/check-receipt"
if [[ $# -gt 0 ]]; then
    exports=$(realpath "$1")
    for file in std.vir inference.vir libtokenizer_std_specs.rlib libconfined_inference.rlib; do
        ln -s "$exports/$file" "$work/$file"
    done
    python3 -B "$d/check_addressed_delivery.py" --exports "$work" --transport-boundary
fi
