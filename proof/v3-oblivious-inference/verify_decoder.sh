#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
source scripts/env.sh
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
bash scripts/verify-stdlib.sh "$work"
export RUST_MIN_STACK=67108864
"$ZDR_VERUS" --edition=2021 --crate-type lib --no-cheating --compile --num-threads 4 \
    --cfg 'feature="decoder"' --cfg 'feature="oblivious-embeddings"' \
    --cfg 'feature="tokenizer"' --cfg 'feature="v3-oblivious"' \
    --import "tokenizer_std_specs=$work/std.vir" --extern "tokenizer_std_specs=$work/libtokenizer_std_specs.rlib" \
    -L "dependency=$work" --triggers-mode silent -o "$work/libv3.rlib" src/lib.rs
