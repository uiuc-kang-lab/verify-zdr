#!/usr/bin/env python3
"""Record checked embedded-build inputs and artifacts; inspect Linux ELF mappings.

This is reproducibility evidence, not a signature, a reproducible-build proof,
or TEE attestation. The local toolchain and filesystem remain trusted.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import struct
import subprocess
import sys

from qwen_provenance import ROOT, file_sha256, source_provenance

OUT = ROOT / 'target/embedded'
ENV_KEYS = ('RUSTUP_TOOLCHAIN', 'RUSTFLAGS', 'CARGO_ENCODED_RUSTFLAGS',
            'RUSTC_WRAPPER', 'RUSTC_WORKSPACE_WRAPPER', 'CARGO_BUILD_TARGET',
            'CC', 'CFLAGS', 'LDFLAGS', 'SOURCE_DATE_EPOCH')


def fingerprint(value: object) -> str:
    return hashlib.sha256(json.dumps(value, sort_keys=True,
                         separators=(',', ':')).encode()).hexdigest()


def record(path: Path) -> dict:
    return {'bytes': path.stat().st_size, 'sha256': file_sha256(path)}


def write_json(path: Path, value: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')


def checked_tokenizer() -> dict:
    path = ROOT / 'models/tokenizer/manifest.json'
    manifest = json.loads(path.read_text())
    lock = json.loads((ROOT / 'models/qwen3-0.6b.json').read_text())
    if (manifest['model'] != lock['model'] or manifest['revision'] != lock['revision']
            or manifest['source_sha256'] != lock['files']['tokenizer.json']):
        raise ValueError('tokenizer manifest does not match the model lock')
    tables = {}
    for name, expected in sorted(manifest['files'].items()):
        if Path(name).name != name:
            raise ValueError('tokenizer table must be a plain filename')
        tables[name] = record(path.parent / name)
        if tables[name]['sha256'] != expected:
            raise ValueError('tokenizer table digest mismatch: ' + name)
    return {'manifest': record(path), 'tables': tables}


def dependency_sources() -> list[dict]:
    """Include actual local dependency bytes, especially the path-based vstd."""
    metadata = json.loads(subprocess.run(
        ['cargo', 'metadata', '--offline', '--locked', '--format-version', '1',
         '--features', 'decoder,tokenizer'], cwd=ROOT, check=True,
        capture_output=True, text=True).stdout)
    dependencies = []
    for package in sorted(metadata['packages'], key=lambda item: item['id']):
        directory = Path(package['manifest_path']).parent
        if directory == ROOT:
            continue
        files = {str(path.relative_to(directory)): file_sha256(path)
                 for path in sorted(directory.rglob('*'))
                 if path.is_file() and not {'target', '.git', '__pycache__'}.intersection(
                     path.relative_to(directory).parts)}
        dependencies.append({'name': package['name'], 'version': package['version'],
                             'source': package['source'],
                             'files_sha256': files,
                             'fingerprint_sha256': fingerprint(files)})
    return dependencies


def capture_inputs() -> dict:
    source = source_provenance()
    package = json.loads((OUT / 'manifest.json').read_text())
    lock = json.loads((ROOT / 'models/qwen3-0.6b.json').read_text())
    baseline = json.loads((ROOT / 'validation/qwen3-reference.json').read_text())
    packed = record(ROOT / '.tools/qwen3/weights.bf16')
    if (baseline.get('passed') is not True or baseline.get('model') != lock
            or package['model_revision'] != lock['revision']
            or package['expanded_f32_sha256'] != baseline['weights_sha256']
            or package['weight_sha256'] != packed['sha256']
            or package['weight_bytes'] != packed['bytes']
            or package['lossless_bf16_roundtrip_checked'] is not True):
        raise ValueError('packed weight manifest does not match the validated assets')
    tools = {}
    for name, command in [('rustc', ['rustc', '-Vv']), ('cargo', ['cargo', '-V']),
                          ('cc', ['cc', '--version'])]:
        tools[name] = subprocess.run(command, check=True, text=True,
                                     capture_output=True).stdout.strip()
    config = {}
    for name in ('.cargo/config', '.cargo/config.toml',
                 '.tools/cargo/config', '.tools/cargo/config.toml'):
        path = ROOT / name
        if path.is_file():
            config[name] = record(path)
    return {
        'source': {'fingerprint_sha256': source['fingerprint_sha256'],
                   'files_sha256': source['files_sha256']},
        'model_lock': record(ROOT / 'models/qwen3-0.6b.json'),
        'model': lock, 'expanded_f32_sha256': package['expanded_f32_sha256'],
        'packed_weights': packed, 'weights_object': record(OUT / 'weights.o'),
        'linker_script': record(OUT / 'weights.ld'),
        'tokenizer': checked_tokenizer(), 'toolchains': tools,
        'dependencies': dependency_sources(),
        'cargo_config': config,
        'environment': {key: os.environ.get(key) for key in ENV_KEYS},
        'host': {'system': platform.system(), 'machine': platform.machine(),
                 'platform': platform.platform(), 'python': sys.version},
    }


def inspect_elf(path: Path, expected_size: int, expected_sha256: str) -> dict:
    """Fail unless the exact weight bytes are in readable, non-W/non-X LOADs.

    Supports native little-endian ELF64 x86-64/AArch64 executables. Checks every
    overlapping segment, including virtual-address aliases and shared pages.
    Uses the validation host's page size. This is static
    loader evidence, not a measurement of mappings after process startup.
    """
    length = path.stat().st_size
    page_size = os.sysconf('SC_PAGE_SIZE')

    def page_overlap(a: int, a_size: int, b: int, b_size: int) -> bool:
        return (a_size > 0 and b_size > 0
                and a // page_size < (b + b_size + page_size - 1) // page_size
                and b // page_size < (a + a_size + page_size - 1) // page_size)

    with path.open('rb') as file:
        def read(offset: int, count: int) -> bytes:
            if offset < 0 or count < 0 or offset + count > length:
                raise ValueError('ELF range exceeds file length')
            file.seek(offset)
            data = file.read(count)
            if len(data) != count:
                raise ValueError('truncated ELF')
            return data

        header = struct.unpack('<16sHHIQQQIHHHHHH', read(0, 64))
        ident, kind, machine, version, _, phoff, shoff, _, ehsize, phsize, phnum, shsize, shnum, shstr = header
        if (ident[:7] != b'\x7fELF\x02\x01\x01' or kind not in (2, 3)
                or machine not in (62, 183) or version != 1 or ehsize != 64
                or phsize != 56 or shsize != 64 or not phnum or not shnum
                or shstr >= shnum or phnum == 0xffff):
            raise ValueError('expected ordinary ELF64 LE x86-64/AArch64 executable')
        if phnum > 4096 or shnum > 65535:
            raise ValueError('ELF table too large')
        sections = [struct.unpack('<IIQQQQIIQQ', read(shoff+i*shsize, shsize))
                    for i in range(shnum)]
        names_section = sections[shstr]
        if names_section[5] > 16 * 1024 * 1024:
            raise ValueError('ELF string table too large')
        names = read(names_section[4], names_section[5])
        selected = []
        for section in sections:
            start = section[0]
            if start >= len(names):
                raise ValueError('ELF section name outside string table')
            end = names.find(b'\0', start)
            if end < 0:
                raise ValueError('unterminated ELF section name')
            if names[start:end] == b'.qwen_weights':
                selected.append(section)
        if len(selected) != 1:
            raise ValueError('expected exactly one .qwen_weights section')
        _, section_kind, flags, address, offset, size, _, _, _, _ = selected[0]
        if section_kind != 1 or flags & 7 != 2 or size != expected_size:
            raise ValueError('weight section must be allocated, read-only, non-executable PROGBITS of the expected size')
        if offset + size > length:
            raise ValueError('weight section exceeds file length')
        digest = hashlib.sha256()
        file.seek(offset)
        remaining = size
        while remaining:
            chunk = file.read(min(remaining, 4 * 1024 * 1024))
            if not chunk:
                raise ValueError('truncated weight data')
            digest.update(chunk)
            remaining -= len(chunk)
        if digest.hexdigest() != expected_sha256:
            raise ValueError('embedded weight bytes do not match the packed model')
        matched = []
        for index in range(phnum):
            ptype, pflags, poff, vaddr, _, filesz, memsz, _ = struct.unpack(
                '<IIQQQQQQ', read(phoff + index * phsize, phsize))
            if ptype != 1:
                continue
            if filesz > memsz or poff + filesz > length:
                raise ValueError('invalid ELF LOAD range')
            overlaps_file = page_overlap(poff, filesz, offset, size)
            overlaps_memory = page_overlap(vaddr, memsz, address, size)
            if overlaps_file or overlaps_memory:
                if pflags != 4:
                    raise ValueError('weight bytes overlap a writable or executable LOAD segment')
                if (poff <= offset and offset + size <= poff + filesz
                        and address == vaddr + offset - poff):
                    matched.append({'index': index, 'flags': 'R', 'file_offset': poff,
                                    'virtual_address': vaddr, 'file_bytes': filesz,
                                    'memory_bytes': memsz})
        if not matched:
            raise ValueError('weight section is not fully mapped by a read-only LOAD')
    return {'passed': True, 'format': 'ELF64 LE',
            'architecture': {62: 'x86_64', 183: 'aarch64'}[machine],
            'weights_offset': offset, 'weights_bytes': size,
            'validation_host_page_bytes': page_size,
            'weights_sha256': expected_sha256, 'load_segments': matched,
            'scope': 'Static ELF loader permissions; no runtime mapping observation.'}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest='action', required=True)
    snap = subs.add_parser('snapshot')
    snap.add_argument('--output', type=Path, default=OUT / 'build-inputs.json')
    snap.add_argument('--cargo-arg', action='append', default=[])
    snap.add_argument('--rustc-arg', action='append', default=[])
    link = subs.add_parser('record-link')
    link.add_argument('--inputs', type=Path, default=OUT / 'build-inputs.json')
    link.add_argument('--rustc-arg', action='append', required=True)
    finish = subs.add_parser('finalize')
    finish.add_argument('--inputs', type=Path, default=OUT / 'build-inputs.json')
    finish.add_argument('--binary', type=Path, default=OUT / 'qwen-embedded')
    finish.add_argument('--output', type=Path, default=OUT / 'deployment-manifest.json')
    elf = subs.add_parser('check-elf')
    elf.add_argument('--binary', type=Path, default=OUT / 'qwen-embedded')
    elf.add_argument('--manifest', type=Path, default=OUT / 'deployment-manifest.json')
    elf.add_argument('--output', type=Path, default=OUT / 'elf-permissions.json')
    args = parser.parse_args()
    if args.action == 'snapshot':
        if not args.cargo_arg:
            parser.error('snapshot requires the exact cargo argument vector')
        data = {'schema': 1, 'inputs': capture_inputs(),
                'commands': {'cargo': args.cargo_arg, 'rustc': args.rustc_arg},
                'git_at_start': source_provenance()['git']}
        write_json(args.output, data)
    elif args.action == 'record-link':
        data = json.loads(args.inputs.read_text())
        if data['inputs'] != capture_inputs():
            raise ValueError('build inputs changed during cargo compilation; rebuild from a stable tree')
        data['commands']['rustc'] = args.rustc_arg
        write_json(args.inputs, data)
    elif args.action == 'finalize':
        data = json.loads(args.inputs.read_text())
        if data['inputs'] != capture_inputs():
            raise ValueError('build inputs changed during compilation; rebuild from a stable tree')
        if not data['commands']['cargo'] or not data['commands']['rustc']:
            raise ValueError('build command arguments are missing')
        data['executable'] = record(args.binary)
        data['build_inputs_sha256'] = fingerprint({'inputs': data['inputs'], 'commands': data['commands']})
        data['created_utc'] = datetime.now(timezone.utc).isoformat()
        data['scope'] = ('Unsigned local build record. Exact source, model, tokenizer, compiler '
                         'versions, command arguments and executable are identified. No independent '
                         'rebuild equivalence, compiler correctness or TEE attestation is claimed.')
        if platform.system() == 'Linux':
            weights = data['inputs']['packed_weights']
            data['elf_permissions'] = inspect_elf(args.binary, weights['bytes'], weights['sha256'])
        write_json(args.output, data)
        print('Wrote deployment manifest:', args.output)
    else:
        data = json.loads(args.manifest.read_text())
        if record(args.binary) != data['executable']:
            raise ValueError('executable differs from deployment manifest')
        weights = data['inputs']['packed_weights']
        result = inspect_elf(args.binary, weights['bytes'], weights['sha256'])
        write_json(args.output, result)
        print('PASS: embedded ELF weight bytes occupy read-only, non-executable LOAD segments.')


if __name__ == '__main__':
    main()
