#!/usr/bin/env bash
set -euo pipefail
source "$(dirname -- "$0")/env.sh"
cd "$ZDR_ROOT"
.tools/reference/bin/python scripts/build-embedded.py
cargo_command=(cargo build --offline --locked --release --features decoder,tokenizer --lib)
manifest_args=(snapshot)
for argument in "${cargo_command[@]}"; do manifest_args+=("--cargo-arg=$argument"); done
.tools/reference/bin/python scripts/build_manifest.py "${manifest_args[@]}"
"${cargo_command[@]}"
extra=(-C debuginfo=0)
if [[ "$(uname -s):$(uname -m)" == Linux:x86_64 ]]; then
    extra+=(-C code-model=large)
fi
if [[ "$(uname -s)" == Linux ]]; then
    # GNU ld on AArch64 otherwise combines .rodata with executable pages.
    extra+=(-C "link-arg=-Wl,-T,$ZDR_ROOT/target/embedded/weights.ld"
        -C "link-arg=-Wl,-z,separate-code")
fi
# Rust 1.100 places dependency artifacts under package-specific build directories.
for depdir in target/release/deps target/release/build/*/*/out; do
    [[ -d "$depdir" ]] && extra+=(-L "dependency=$depdir")
done
rustc_command=(rustc --edition 2021 -O deployment/embedded.rs \
    --extern confined_inference=target/release/libconfined_inference.rlib \
    -L dependency=target/release/deps -C panic=abort \
    -C "link-arg=$ZDR_ROOT/target/embedded/weights.o" "${extra[@]}" \
    -o target/embedded/qwen-embedded)
manifest_args=(record-link)
for argument in "${rustc_command[@]}"; do manifest_args+=("--rustc-arg=$argument"); done
.tools/reference/bin/python scripts/build_manifest.py "${manifest_args[@]}"
"${rustc_command[@]}"
.tools/reference/bin/python - <<'PY'
import hashlib, json
from pathlib import Path
out = Path('target/embedded')
p = out/'qwen-embedded'
with p.open('rb') as f:
    digest = hashlib.file_digest(f, 'sha256').hexdigest()
manifest = json.loads((out/'manifest.json').read_text())
manifest.update(executable_sha256=digest, executable_bytes=p.stat().st_size)
(out/'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
print(f'Embedded executable: {p} ({p.stat().st_size} bytes)')
PY
.tools/reference/bin/python scripts/build_manifest.py finalize
