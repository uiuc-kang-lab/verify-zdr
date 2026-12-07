#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
source ../../../scripts/env.sh

# A frozen local record of the two upstream Cargo.lock files. All candidate
# package versions/checksums must remain represented by our isolated lockfile.
python3 - <<'PY'
import json, tomllib
from pathlib import Path
expected = json.loads(Path('upstream-packages.json').read_text())
actual = tomllib.loads(Path('Cargo.lock').read_text())['package']
for package in expected['packages']:
    matches = [p for p in actual if p['name'] == package['name'] and p['version'] == package['version']]
    if len(matches) != 1 or any(matches[0].get(k) != v for k, v in package.items()):
        raise SystemExit(f'Upstream package mismatch: {package["name"]} {package["version"]}')
print(f'Pinned upstream packages matched: {len(expected["packages"])}')
PY

# Cargo only discovers this directory's config when invoked from within it.
# Set the flags explicitly as well so a caller's environment cannot silently
# replace the software backends. No production compilation uses these flags.
env -u CARGO_ENCODED_RUSTFLAGS \
    RUSTFLAGS='--cfg sha2_backend="soft" --cfg chacha20_backend="soft" --cfg poly1305_backend="soft"' \
    cargo test --locked --release --no-fail-fast "$@"
