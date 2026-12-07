#!/usr/bin/env bash
set -euo pipefail
source "$(dirname -- "$0")/env.sh"
cd "$ZDR_ROOT"
cargo build --offline --locked --release --features decoder --example qwen_logits
.tools/reference/bin/python scripts/compare-qwen.py
