#!/usr/bin/env bash
set -euo pipefail
source "$(dirname -- "${BASH_SOURCE[0]}")/env.sh"
cd "$ZDR_ROOT"
prototype="$ZDR_ROOT/experiments/native-float"
"$ZDR_VERUS" --crate-type lib --no-cheating "$prototype/lib.rs"
python3 "$prototype/check-mutations.py"
cargo test --offline --locked --manifest-path "$prototype/Cargo.toml"
cargo test --offline --locked --release --manifest-path "$prototype/Cargo.toml"
cargo rustc --offline --locked --release --manifest-path "$prototype/Cargo.toml" \
    --example codegen -- --emit=asm,llvm-ir
cargo run --offline --locked --release --manifest-path "$prototype/Cargo.toml" --example codegen
python3 "$prototype/check-codegen.py"
