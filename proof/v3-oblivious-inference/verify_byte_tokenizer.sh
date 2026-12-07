#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
source scripts/env.sh
exports=$(realpath "$1")
cfg=()
case "${2:-}" in
    --cache-categories) cfg=(--cfg cache_categories) ;;
    --record-bpe|--fixed-initialization|--paired-bpe|--piece-budget|--full-output|--record-merges|--ordered-packing) cfg=(--cfg cache_categories --cfg fixed_piece --cfg added_positions --cfg segment_schedule --cfg record_bpe) ;;
    --bpe-tables|--segment-schedule) cfg=(--cfg cache_categories --cfg fixed_piece --cfg added_positions --cfg segment_schedule) ;;
    --added-positions) cfg=(--cfg cache_categories --cfg fixed_piece --cfg added_positions) ;;
    --fixed-piece|--fixed-added) cfg=(--cfg cache_categories --cfg fixed_piece) ;;
    "") ;;
    *) exit 2 ;;
esac
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
d=proof/v3-oblivious-inference
PYTHONPATH="$d" python3 -B - "$work" "${2:-}" <<'PY'
from pathlib import Path
import sys
from stage_byte_tokenizer import install
install(Path(sys.argv[1]), cache_categories=sys.argv[2] == "--cache-categories", fixed_piece=sys.argv[2] == "--fixed-piece", fixed_added=sys.argv[2] == "--fixed-added", added_positions=sys.argv[2] == "--added-positions", segment_schedule=sys.argv[2] == "--segment-schedule", bpe_tables=sys.argv[2] == "--bpe-tables", record_bpe=sys.argv[2] == "--record-bpe", fixed_initialization=sys.argv[2] == "--fixed-initialization", paired_bpe=sys.argv[2] == "--paired-bpe", piece_budget=sys.argv[2] == "--piece-budget", full_output=sys.argv[2] == "--full-output", record_merges=sys.argv[2] == "--record-merges", ordered_packing=sys.argv[2] == "--ordered-packing")
PY
cp "$d"/{composition_scan.rs,fixed_normalized_bytes.rs,check_byte_tokenizer.rs} "$work/"
"$ZDR_VERUS" "${cfg[@]}" --edition=2021 --compile -C opt-level=2 -o "$work/byte-tokenizer" --no-cheating --triggers-mode silent \
    --import "confined_inference=$exports/inference.vir" --extern "confined_inference=$exports/libconfined_inference.rlib" \
    -L "dependency=$exports" "$work/check_byte_tokenizer.rs"
"$work/byte-tokenizer"
