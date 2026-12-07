#!/usr/bin/env bash
# Full host validation; public fixtures are intentionally persisted under target/.
set -euo pipefail
source "$(dirname -- "$0")/env.sh"
cd "$ZDR_ROOT"
cargo test --offline --locked --features decoder,tokenizer
.tools/reference/bin/python scripts/check-cache-borrows.py
./scripts/verify.sh --triggers-mode silent
./scripts/check-proof-regressions.sh
python3 scripts/check-native-arithmetic-proofs.py
python3 scripts/check-transformer-proofs.py
python3 scripts/check-weight-proofs.py
python3 scripts/check-attention-proofs.py
python3 scripts/check-decoder-cache-proofs.py
python3 scripts/check-output-proofs.py
python3 scripts/check-decoder-isolation-proofs.py
cargo run --offline --locked --release --manifest-path experiments/rope-generator/Cargo.toml -- --check src/rope_data.rs
.tools/reference/bin/python scripts/test-build-manifest.py
cargo build --offline --locked --release --features decoder,tokenizer --examples
if [[ "$(uname -s):$(uname -m)" == Darwin:arm64 ]]; then
    python3 scripts/check-arithmetic-codegen.py
fi
.tools/reference/bin/python scripts/check-qwen-isolation.py
.tools/reference/bin/python scripts/check-tokenizer.py
.tools/reference/bin/python scripts/compare-qwen.py
.tools/reference/bin/python scripts/check-generation.py
.tools/reference/bin/python scripts/long-context-qwen.py
./scripts/check-targets.sh
./scripts/build-embedded.sh
.tools/reference/bin/python scripts/check-embedded.py
