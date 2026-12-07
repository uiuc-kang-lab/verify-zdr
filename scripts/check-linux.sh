#!/usr/bin/env bash
# Native Linux validation with public fixtures. Does not provision a VM.
set -euo pipefail
if [[ "$(uname -s)" != Linux ]]; then
    printf 'Run this script on a native Linux x86_64 or aarch64 host. No Linux execution was performed.\n' >&2
    exit 1
fi
case "$(uname -m)" in
    x86_64|aarch64|arm64) ;;
    *) printf 'Unsupported Linux architecture: %s\n' "$(uname -m)" >&2; exit 1 ;;
esac
source "$(dirname -- "$0")/env.sh"
cd "$ZDR_ROOT"
python=.tools/reference/bin/python
if [[ ! -x "$python" || ! -f .tools/qwen3/weights.f32 ]]; then
    printf 'Prepare the pinned toolchain, Python environment, and model first; see docs/linux-validation.md.\n' >&2
    exit 1
fi
out="target/linux-validation/$(uname -m)"
mkdir -p "$out"
# Remove only the previous success receipt, so an interrupted run cannot look new.
rm -f "$out/success.json"
"$python" scripts/test-build-manifest.py
cargo test --offline --locked --features decoder,tokenizer
"$python" scripts/check-cache-borrows.py
./scripts/verify.sh
./scripts/check-proof-regressions.sh
python3 scripts/check-native-arithmetic-proofs.py
python3 scripts/check-transformer-proofs.py
python3 scripts/check-weight-proofs.py
python3 scripts/check-attention-proofs.py
python3 scripts/check-decoder-cache-proofs.py
python3 scripts/check-output-proofs.py
python3 scripts/check-decoder-isolation-proofs.py
cargo run --offline --locked --release --manifest-path experiments/rope-generator/Cargo.toml -- --check src/rope_data.rs
cargo build --offline --locked --release --features decoder,tokenizer --examples
.tools/reference/bin/python scripts/check-qwen-isolation.py
"$python" scripts/check-tokenizer.py --report "$out/tokenizer-reference.json"
"$python" scripts/compare-qwen.py
"$python" scripts/check-generation.py
"$python" scripts/long-context-qwen.py
./scripts/build-embedded.sh
"$python" scripts/build_manifest.py check-elf --output "$out/elf-permissions.json"
"$python" scripts/check-embedded.py
"$python" - "$out" <<'PY'
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import platform
import shutil
import sys

out = Path(sys.argv[1])
reports = {
    'cache-borrows.json': Path('target/cache-borrows/report.json'),
    'request-isolation.json': Path('target/qwen-isolation/report.json'),
    'logit-reference.json': Path('target/qwen-reference/report.json'),
    'generation-reference.json': Path('target/qwen-generation/report.json'),
    'long-context-reference.json': Path('target/qwen-long-context/report.json'),
    'embedded-reference.json': Path('validation/embedded-reference.json'),
    'deployment-manifest.json': Path('target/embedded/deployment-manifest.json'),
}
for name, path in reports.items():
    data = json.loads(path.read_text())
    if name != 'deployment-manifest.json' and data.get('passed') is not True:
        raise SystemExit('Validation did not pass: ' + str(path))
    shutil.copyfile(path, out / name)
digests = {}
for path in sorted(out.glob('*.json')):
    if path.name != 'success.json':
        with path.open('rb') as file:
            digests[path.name] = hashlib.file_digest(file, 'sha256').hexdigest()
(out / 'success.json').write_text(json.dumps({
    'passed': True, 'host': platform.platform(), 'architecture': platform.machine(),
    'created_utc': datetime.now(timezone.utc).isoformat(), 'reports_sha256': digests,
    'scope': 'Native Linux host inference and static ELF validation; not a TEE run.',
}, indent=2) + '\n')
print('PASS: native Linux validation evidence:', out)
PY
