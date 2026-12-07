"""Check pinned model assets and identify the code used by host reference tests.

This is a development helper, not an enclave attestation mechanism. It assumes
the local files are not changed between verification and use by a test process.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess
from collections.abc import Iterable
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
WEIGHT_BYTES = 2_384_199_680


def file_sha256(path: Path) -> str:
    with path.open('rb') as source:
        return hashlib.file_digest(source, 'sha256').hexdigest()


def _checked_files(directory: Path, expected: dict[str, str]) -> dict[str, str]:
    if not directory.is_dir():
        raise RuntimeError(f'checkpoint directory does not exist: {directory}')
    actual_names = {path.name for path in directory.iterdir() if path.is_file()}
    if actual_names != set(expected):
        missing = sorted(set(expected) - actual_names)
        extra = sorted(actual_names - set(expected))
        raise RuntimeError(f'checkpoint file set differs from lock: missing={missing}, extra={extra}')
    checked = {}
    for name, digest in sorted(expected.items()):
        if Path(name).name != name:
            raise RuntimeError(f'checkpoint lock must contain plain filenames: {name!r}')
        actual = file_sha256(directory / name)
        if actual != digest:
            raise RuntimeError(f'checkpoint hash mismatch: {name}')
        checked[name] = actual
    return checked


def source_provenance() -> dict[str, Any]:
    """Fingerprint runtime/build/test sources, including uncommitted changes.

    Reports themselves and ignored downloaded toolchains are excluded. Git
    status is metadata only: the fingerprint captures the actual source bytes.
    The tested executable's separate hash identifies the built artifact. This
    contemporaneous source snapshot is not an attested link between those files
    and an independently supplied executable.
    """
    files = []
    for name in ('Cargo.toml', 'Cargo.lock'):
        path = ROOT / name
        if path.is_file():
            files.append(path)
    for name in ('src', 'scripts', 'models', 'deployment', 'examples', 'tests', 'proof'):
        directory = ROOT / name
        if directory.is_dir():
            files.extend(path for path in directory.rglob('*')
                         if path.is_file() and '__pycache__' not in path.parts)
    digests = {str(path.relative_to(ROOT)): file_sha256(path) for path in sorted(files)}
    fingerprint = hashlib.sha256(
        json.dumps(digests, sort_keys=True, separators=(',', ':')).encode('utf-8')
    ).hexdigest()
    git = {'commit': None, 'porcelain': None, 'available': False}
    try:
        commit = subprocess.run(
            ['git', '-C', str(ROOT), 'rev-parse', 'HEAD'],
            check=True, capture_output=True, text=True,
        ).stdout.strip()
        status = subprocess.run(
            ['git', '-C', str(ROOT), 'status', '--porcelain=v1', '--untracked-files=normal'],
            check=True, capture_output=True, text=True,
        ).stdout
        git = {'commit': commit, 'porcelain': status, 'available': True}
    except (OSError, subprocess.CalledProcessError):
        pass
    return {'git': git, 'fingerprint_sha256': fingerprint, 'files_sha256': digests,
            'scope': 'Validation-time source snapshot; not an attested link between these sources and the separately hashed executable.'}


def verify_assets(executable: Path | str | None = None) -> dict[str, Any]:
    """Reject stale/mismatched assets and return JSON-serializable provenance.

    Verifies every checkpoint file against models/qwen3-0.6b.json, and verifies
    the converted FP32 file against the passing, checked-in baseline report.
    The latter report must identify exactly the same pinned model lock. No
    downloads, inference, or filesystem mutations occur.
    """
    data = ROOT / '.tools/qwen3'
    lock_path = ROOT / 'models/qwen3-0.6b.json'
    lock = json.loads(lock_path.read_text())
    snapshot = Path((data / 'snapshot.txt').read_text().strip())
    checked = _checked_files(snapshot, lock['files'])
    baseline = json.loads((ROOT / 'validation/qwen3-reference.json').read_text())
    if baseline.get('passed') is not True or baseline.get('model') != lock:
        raise RuntimeError('baseline report must pass and identify the current model lock')
    weights = data / 'weights.f32'
    if weights.stat().st_size != WEIGHT_BYTES:
        raise RuntimeError('converted FP32 weights have the wrong length')
    weight_digest = file_sha256(weights)
    if weight_digest != baseline.get('weights_sha256'):
        raise RuntimeError('converted FP32 weights differ from the validated baseline')
    result = {
        'model': lock['model'],
        'revision': lock['revision'],
        'model_lock_sha256': file_sha256(lock_path),
        'snapshot_files_sha256': checked,
        'weights_sha256': weight_digest,
        'weight_bytes': WEIGHT_BYTES,
        'source': source_provenance(),
    }
    if executable is not None:
        binary = Path(executable).resolve(strict=True)
        if not binary.is_file():
            raise RuntimeError('test executable is not a regular file')
        result['executable'] = {
            'path': str(binary),
            'bytes': binary.stat().st_size,
            'sha256': file_sha256(binary),
        }
    return result


def require_same_assets(saved: dict[str, Any], current: dict[str, Any]) -> None:
    """Reject cached reference outputs from different checkpoint/weight assets.

    A caller reusing reference output must additionally check generation settings,
    input hashes, package versions, and the reference script's source hash.
    Source/executable identity is intentionally not compared here: a fresh Rust
    build may be compared against an unchanged reference implementation.
    """
    for key in ('model', 'revision', 'model_lock_sha256', 'snapshot_files_sha256',
                'weights_sha256', 'weight_bytes'):
        if key not in saved or saved[key] != current[key]:
            raise RuntimeError(f'cached reference asset provenance differs: {key}')


def require_same_settings(
    saved: dict[str, Any], current: dict[str, Any], keys: Iterable[str]
) -> None:
    """Check a caller-selected set of reference settings before cache reuse."""
    for key in keys:
        if key not in saved or key not in current or saved[key] != current[key]:
            raise RuntimeError(f'cached reference setting differs: {key}')
