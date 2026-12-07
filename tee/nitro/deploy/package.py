#!/usr/bin/env python3
"""Prepare public deployment artifacts; never handles inference requests."""
import argparse
import hashlib
import json
import shutil
import struct
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'tee' / 'release'))
import gate
MODEL_BYTES = 1192099840
MODEL_HASH = 'a74093f6d736652f709bbfd39c436c32601125d56c674215a4b67153cf1805e9'

def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()

def tokenizer_digest():
    return gate.tokenizer_digest(ROOT)

def check_static_elf(path):
    data = path.read_bytes()
    if len(data) < 64 or data[:6] != b'\x7fELF\x02\x01':
        raise ValueError('expected a 64-bit little-endian Linux ELF')
    machine = struct.unpack_from('<H', data, 18)[0]
    if machine not in (62, 183):
        raise ValueError('unsupported ELF architecture')
    offset = struct.unpack_from('<Q', data, 32)[0]
    stride, count = struct.unpack_from('<HH', data, 54)
    if stride < 56 or count == 0 or offset + stride * count > len(data):
        raise ValueError('invalid ELF program headers')
    for i in range(count):
        kind = struct.unpack_from('<I', data, offset + i * stride)[0]
        if kind == 3:
            raise ValueError('ELF requires a dynamic interpreter; build the musl target')
    return {62: 'x86_64', 183: 'aarch64'}[machine]

def prepare(binary, model, output, receipt=None, verification_key=None, relay=None):
    if receipt is None or verification_key is None or relay is None:
        raise ValueError('packaging requires a signed release receipt, pinned key and both binaries')
    checked = gate.validate_build(receipt, verification_key,
                                  {'nitro-service': binary, 'nitro-relay': relay}, ROOT)
    architecture = check_static_elf(binary)
    if architecture != gate.TARGETS[checked['inputs']['target']]:
        raise ValueError('binary architecture does not match release target')
    if model.stat().st_size != MODEL_BYTES or digest(model) != MODEL_HASH:
        raise ValueError('model does not match the validated lossless BF16 checkpoint')
    output.mkdir(parents=True, exist_ok=True)
    # Copy before hashing the artifact to bind precisely the bytes packaged.
    shutil.copyfile(binary, output / 'service')
    (output / 'service').chmod(0o755)
    if gate.record(output / 'service') != checked['binaries']['nitro-service']:
        raise ValueError('service changed during packaging')
    shutil.copyfile(relay, output.parent / 'nitro-relay')
    (output.parent / 'nitro-relay').chmod(0o755)
    if gate.record(output.parent / 'nitro-relay') != checked['binaries']['nitro-relay']:
        raise ValueError('relay changed during packaging')
    shutil.copyfile(model, output / 'model.bf16')
    if digest(output / 'model.bf16') != MODEL_HASH:
        raise ValueError('model changed during packaging')
    if gate.record(output / 'model.bf16') != checked['model']:
        raise ValueError('packaged model is not the model used by the encrypted integration test')
    tokenizer = tokenizer_digest()
    if tokenizer != checked['inputs']['tokenizer_sha256']:
        raise ValueError('tokenizer tables differ from the checked source')
    manifest = dict(version=1, executable_sha256=digest(output / 'service'),
                    model_sha256=MODEL_HASH, tokenizer_sha256=tokenizer, model_bytes=MODEL_BYTES)
    (output / 'deployment.json').write_text(json.dumps(manifest, indent=2) + '\n')
    shutil.copyfile(ROOT / 'models/LICENSE-QWEN', output / 'MODEL-LICENSE')
    shutil.copyfile(Path(__file__).with_name('Dockerfile'), output / 'Dockerfile')
    (output.parent / 'architecture.txt').write_text(architecture + '\n')

def policy(manifest_path, measurements_path, output):
    manifest = json.loads(manifest_path.read_text())
    measurements = json.loads(measurements_path.read_text())['Measurements']
    measured = gate.checked_measurements(measurements)
    pcrs = {}
    for index in range(3):
        pcrs[f'pcr{index}'] = measured[f'PCR{index}']
    output.write_text(json.dumps(dict(manifest=manifest, **pcrs), indent=2) + '\n')

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest='command', required=True)
    prepare_args = sub.add_parser('prepare')
    for arg in ('binary', 'model', 'output'): prepare_args.add_argument(arg, type=Path)
    prepare_args.add_argument('--receipt', type=Path, required=True)
    prepare_args.add_argument('--verification-key', type=Path, required=True)
    prepare_args.add_argument('--relay', type=Path, required=True)
    policy_args = sub.add_parser('policy')
    for arg in ('manifest', 'measurements', 'output'): policy_args.add_argument(arg, type=Path)
    args = parser.parse_args()
    if args.command == 'prepare':
        prepare(args.binary, args.model, args.output, args.receipt, args.verification_key, args.relay)
    else: policy(args.manifest, args.measurements, args.output)
