#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
source scripts/env.sh
artifacts=$(mktemp -d)
trap 'rm -rf "$artifacts"' EXIT
bash scripts/verify-stdlib.sh "$artifacts"
"$ZDR_VERUS" --edition=2021 --crate-type lib --no-cheating --compile --num-threads 4 \
    --import "tokenizer_std_specs=$artifacts/std.vir" \
    --extern "tokenizer_std_specs=$artifacts/libtokenizer_std_specs.rlib" -L "dependency=$artifacts" \
    --triggers-mode silent -o "$artifacts/libprompt.rlib" proof/v3-oblivious-inference/prompt_harness.rs
python3 -B proof/v3-oblivious-inference/prompt_capacity.py
