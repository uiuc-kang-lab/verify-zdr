#!/usr/bin/env bash
set -euo pipefail
source "$(dirname -- "${BASH_SOURCE[0]}")/env.sh"
cd "$ZDR_ROOT"
cargo test --offline --locked "$@"
cargo build --offline --locked --release --lib
