#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
source scripts/env.sh
exports=$(realpath "$1")
d=proof/v3-oblivious-inference
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$d"/{record_piece_merges,check_record_piece_merges}.rs "$work/"
python3 - "$d/fixed_piece.rs" "$work/pick.rs" <<'PYTHON'
from pathlib import Path
import sys
source = Path(sys.argv[1]).read_text()
first = source.index("#[inline(always)]\nfn pick(")
last = source.index("\n}\n", first) + 2
Path(sys.argv[2]).write_text("verus! {\n" + source[first:last] + "\n}\n")
PYTHON
# Only the selector's module path differs from the staged tokenizer crate.
sed 's/use super::super::super::category_cache::fixed_piece::pick;/use super::pick;/' \
    "$d/bpe_tables.rs" > "$work/bpe_tables.rs"
"$ZDR_VERUS" --edition=2021 --no-cheating --compile -C opt-level=3 \
    --import "confined_inference=$exports/inference.vir" --extern "confined_inference=$exports/libconfined_inference.rlib" \
    -L "dependency=$exports" -o "$work/record-merges" "$work/check_record_piece_merges.rs"
python3 -B "$d/check_record_rounds_native.py" "$work/record-merges"
"$work/record-merges"
