#!/usr/bin/env python3
"""Fail-closed local check/build receipts. The operator must pin the signing key.

This records a trusted builder's observations, not a proof of compiler correctness,
independent audit, reproducible EIF, hardware isolation, or side-channel resistance.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SCHEMA = 'confined-release-v1'
TARGETS = {'x86_64-unknown-linux-musl': 'x86_64',
           'aarch64-unknown-linux-musl': 'aarch64'}
EXCLUDED = {'.git', '__pycache__'}
TOKENIZER_TABLES = ('byte_tokens', 'bytes', 'combining', 'compositions', 'decompositions',
                    'letters', 'merges', 'numbers', 'offsets', 'spaces')
MODEL_TEST = 'real_model_through_encrypted_service'
# Component checkers produce different receipt formats. Each records the
# full boundary result and fingerprints for the inputs used by that checker.
APPLICATION_PROOFS = {
    'noise-packets': ('check-receipt.json', 'boundary_verification', 'source_sha256'),
    'attested-receipt': ('receipt.json', 'boundary', 'inputs'),
    'adaptive-receipt': ('receipt.json', 'boundary', 'inputs'),
    'signed-report': ('receipt.json', 'verus', 'inputs'),
    'binding-monitor': ('receipt.json', 'verus', 'inputs'),
    'online-oracle': ('receipt.json', 'verus', 'inputs'),
    'entropy-sampling': ('receipt.json', 'verus', 'inputs'),
    'public-key-sampling': ('receipt.json', 'verus', 'inputs'),
}
EIF_INSPECT_COMMAND = ['nitro-cli', 'describe-eif', '--eif-path', 'service.eif']


def canonical(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True) + '\n').encode()


def fingerprint(value):
    return hashlib.sha256(canonical(value)).hexdigest()


def digest(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for block in iter(lambda: f.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def record(path):
    p = Path(path)
    if p.is_symlink() or not p.is_file():
        raise ValueError('expected a regular, non-symlink artifact: ' + str(p))
    return {'bytes': p.stat().st_size, 'sha256': digest(p)}


def run(command, root=ROOT, env=None):
    return subprocess.run(command, cwd=root, env=env, check=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True).stdout.strip()


def tree_files(directory, excluded=EXCLUDED, excluded_paths=()):
    """Walk actual bytes, including ignored Rust/include inputs; never follow links."""
    result = {}
    for current, dirs, files in os.walk(directory, followlinks=False):
        for name in list(dirs):
            p = Path(current) / name
            if name in excluded or str(p.relative_to(directory)) in excluded_paths:
                dirs.remove(name)
            elif p.is_symlink():
                raise ValueError('symlink source directory: ' + str(p))
        for name in sorted(files):
            if name in excluded or name == '.DS_Store' or name.endswith(('.pyc', '.pyo')):
                continue
            p = Path(current) / name
            result[str(p.relative_to(directory))] = dict(record(p), executable=bool(p.stat().st_mode & 0o111))
    return dict(sorted(result.items()))


def source_inventory(root=ROOT):
    # Exclude known top-level tool/output locations, never every nested folder
    # with the same basename (e.g. src/target/input.rs is a source input).
    files = tree_files(root, excluded_paths={'.tools', 'target', 'tee/target',
                       'tee/boundary/target', 'tee/producer/target',
                       'proof/crypto-reuse/adapter/target', '.agents', '.codex'})
    status = run(['git', 'status', '--porcelain=v1', '--untracked-files=all'], root)
    tracked = set(run(['git', 'ls-files', '-z'], root).split('\0'))
    untracked_inputs = sorted(set(files) - tracked)
    return {'commit': run(['git', 'rev-parse', 'HEAD'], root),
            'dirty': bool(status or untracked_inputs), 'untracked_inputs': untracked_inputs,
            'status': status.splitlines(), 'files': files, 'sha256': fingerprint(files)}


def tokenizer_digest(root=ROOT):
    h = hashlib.sha256(b'confined-nitro/tokenizer/v1\0')
    for name in TOKENIZER_TABLES:
        name += '.bin'
        data = (root / 'models/tokenizer' / name).read_bytes()
        h.update(name.encode() + b'\0')
        h.update(len(data).to_bytes(8, 'big'))
        h.update(data)
    return h.hexdigest()


def normalize_metadata(metadata, root=ROOT):
    """Portable package identities; bind resolved feature sets and dependency edges."""
    names = {p['id']: p['name'] + '@' + p['version'] + ':' + (p['source'] or 'local')
             for p in metadata['packages']}
    if len(set(names.values())) != len(names):
        raise ValueError('ambiguous dependency identity')
    nodes = metadata.get('resolve', {}).get('nodes', [])
    return sorted([{'id': names[n['id']], 'features': sorted(n['features']),
                    'dependencies': sorted(names[d] for d in n['dependencies'])}
                   for n in nodes], key=lambda n: n['id'])


def dependency_inventory(root=ROOT, target=None):
    base = ['cargo', 'metadata', '--manifest-path', 'tee/Cargo.toml',
            '--locked', '--offline', '--format-version', '1']
    metadata = json.loads(run(base + ['--all-features'], root))
    root_metadata = json.loads(run(['cargo', 'metadata', '--manifest-path', 'Cargo.toml',
                                   '--locked', '--offline', '--format-version', '1', '--all-features'], root))
    packages = {p['id']: p for graph in (metadata, root_metadata) for p in graph['packages']}
    dependencies = []
    for p in sorted(packages.values(), key=lambda p: (p['name'], p['version'])):
        directory = Path(p['manifest_path']).parent.resolve()
        # Repository packages are already captured in full, including vendored NSM.
        try:
            relative = directory.relative_to(root.resolve())
        except ValueError:
            relative = None
        if relative is not None and '.tools' not in relative.parts:
            continue
        print('Inventory dependency ' + p['name'] + ' ' + p['version'], flush=True)
        files = tree_files(directory, {'.git', '__pycache__'})
        dependencies.append({'name': p['name'], 'version': p['version'],
                             'source': p['source'], 'files': files, 'sha256': fingerprint(files)})
    graphs = {'checks': normalize_metadata(metadata, root),
              'root_checks': normalize_metadata(root_metadata, root)}
    if target:
        service = json.loads(run(base + ['--no-default-features', '--features',
                                        'confined-nitro/service', '--filter-platform', target], root))
        graphs['service'] = normalize_metadata(service, root)
    return {'trees': dependencies, 'graphs': graphs}


def tool_record(command, binary=None, root=ROOT):
    path = Path(binary or shutil.which(command[0]) or '').resolve()
    if not path.is_file():
        raise ValueError('tool unavailable: ' + command[0])
    return {'version': run(command, root), 'binary': record(path)}


def checked_environment(root=ROOT):
    # Configuration outside the source inventory must not silently alter Cargo.
    for ancestor in (root.resolve(), *root.resolve().parents):
        for name in ('config', 'config.toml'):
            p = ancestor / '.cargo' / name
            if p.is_file() and ancestor != root.resolve():
                raise ValueError('external Cargo configuration is not permitted: ' + str(p))
    cargo_home = Path(os.environ.get('CARGO_HOME', Path.home() / '.cargo'))
    for name in ('config', 'config.toml'):
        if (cargo_home / name).exists():
            raise ValueError('CARGO_HOME configuration is not permitted for this gate')
    bad = [k for k in os.environ if k in {
        'RUSTFLAGS', 'CARGO_ENCODED_RUSTFLAGS', 'RUSTDOCFLAGS', 'RUSTC', 'RUSTDOC',
        'RUSTC_WRAPPER', 'RUSTC_WORKSPACE_WRAPPER', 'RUSTUP_DIST_SERVER',
        'RUSTUP_UPDATE_ROOT', 'CC', 'CXX', 'CFLAGS', 'CXXFLAGS', 'CPPFLAGS',
        'LDFLAGS', 'AR', 'RANLIB', 'LIBRARY_PATH', 'COMPILER_PATH', 'GCC_EXEC_PREFIX',
        'CPATH', 'C_INCLUDE_PATH', 'CPLUS_INCLUDE_PATH', 'OBJC_INCLUDE_PATH',
        'RUSTC_BOOTSTRAP', 'RUSTC_BOOTSTRAP_KEY', 'LD_PRELOAD', 'LD_LIBRARY_PATH', 'DYLD_INSERT_LIBRARIES',
        'DYLD_LIBRARY_PATH', 'PYTHONPATH', 'PYTHONHOME', 'PYTHONSTARTUP', 'BASH_ENV', 'ENV',
    } or k.startswith(('CARGO_BUILD_', 'CARGO_TARGET_', 'CARGO_PROFILE_', 'CARGO_ENCODED_',
                       'OPENSSL_', 'CC_', 'CXX_', 'CFLAGS_', 'AR_'))]
    bad = [k for k in bad if k != 'CARGO_TARGET_DIR' and os.environ[k]]
    if bad:
        raise ValueError('unapproved build override(s): ' + ', '.join(sorted(bad)))
    environment = {k: os.environ.get(k) for k in ('RUSTUP_TOOLCHAIN', 'SOURCE_DATE_EPOCH')}
    # This selects the authenticated native-wipe tool cache, never an existing
    # proof/artifact or a way to skip a check. The checker independently binds
    # its actual archives, sources and tool bytes before and after execution.
    wipe_tools = os.environ.get('ZDR_NATIVE_WIPE_TOOLS')
    if wipe_tools is not None and not wipe_tools.strip():
        raise ValueError('ZDR_NATIVE_WIPE_TOOLS must name a tool directory')
    wipe_tools = Path(wipe_tools) if wipe_tools is not None else Path('.tools/crypto-reuse/curves')
    environment['ZDR_NATIVE_WIPE_TOOLS'] = str((root / wipe_tools).resolve())
    gmp_archive = os.environ.get('ZDR_NATIVE_WIPE_GMP_ARCHIVE')
    if gmp_archive is not None and not gmp_archive.strip():
        raise ValueError('ZDR_NATIVE_WIPE_GMP_ARCHIVE must name a static archive')
    environment['ZDR_NATIVE_WIPE_GMP_ARCHIVE'] = (
        str((root / gmp_archive).resolve()) if gmp_archive is not None else None)
    return environment


def capture_inputs(root=ROOT, target=None):
    environment = checked_environment(root)
    rustc = run(['rustup', 'which', 'rustc'], root)
    cargo = run(['rustup', 'which', 'cargo'], root)
    verus = Path(os.environ['ZDR_VERUS']).resolve()
    tools = {'rustc': tool_record(['rustc', '-Vv'], rustc, root),
             'cargo': tool_record(['cargo', '-V'], cargo, root),
             'verus': tool_record([str(verus), '--version'], verus, root),
             'python': tool_record([sys.executable, '--version'], sys.executable, root),
             'cc': tool_record(['cc', '--version'], root=root)}
    # Verus delegates to these binaries and its precompiled vstd; version alone
    # is not a binding to the verification engine or solver actually present.
    verifier_files = tree_files(verus.parent, {'target', '__pycache__'})
    sysroot = Path(run(['rustc', '--print', 'sysroot'], root))
    rust_libraries = tree_files(sysroot / 'lib', {'__pycache__'})
    # The packet model and signed-report games load different CryptoVerif libraries.
    # Capture both alongside the executable outside the source inventory.
    noise_tools = {name: record(root / name) for name in (
        '.tools/formal/cryptoverif2.13/cryptoverif', '.tools/formal/cryptoverif2.13/default.cvl',
        '.tools/formal/cryptoverif2.13/examples/noiseNK/mylib.cvl')}
    return {'source': source_inventory(root), 'dependencies': dependency_inventory(root, target),
            'tokenizer_sha256': tokenizer_digest(root),
            'tools': tools, 'verifier_files': verifier_files, 'rust_libraries': rust_libraries,
            'noise_tools': noise_tools,
            'environment': environment,
            'host': {'system': platform.system(), 'machine': platform.machine()},
            'target': target}


def required_checks(root=ROOT, real_model=False):
    checks = [('root-proof', ['bash', 'scripts/verify.sh', '--triggers-mode', 'silent'])]
    proofs = sorted(set(root.glob('scripts/check-*-proofs.py')) |
                    {root / 'scripts/check-proof-regressions.py'})
    checks += [(p.stem, [sys.executable, str(p.relative_to(root))]) for p in proofs]
    checks += [
        ('boundary-proof', ['bash', 'tee/boundary/verify.sh', '--triggers-mode', 'silent']),
        ('boundary-proof-regressions', [sys.executable, 'tee/boundary/check-proof-regressions.py']),
        ('observer-proof-regressions', [sys.executable, 'tee/boundary/check-observer-proofs.py']),
        ('client-freshness-proof-regressions', [sys.executable, 'tee/boundary/check-client-freshness-proofs.py']),
        ('lifecycle-proof-regressions', [sys.executable, 'tee/boundary/check-lifecycle-proofs.py']),
        ('effects-proof-regressions', [sys.executable, 'tee/boundary/check-effects-proofs.py']),
        ('attestation-parser-proof-regressions', [sys.executable, 'tee/boundary/check-cbor-proofs.py']),
        ('attestation-document-proof-regressions', [sys.executable, 'tee/boundary/check-attestation-document-proofs.py']),
        ('attestation-acceptance-proof-regressions', [sys.executable, 'tee/boundary/check-attestation-acceptance-proofs.py']),
        ('stream-proof-regressions', [sys.executable, 'tee/boundary/check-stream-proofs.py']),
        ('loader-entropy-proof-regressions', [sys.executable, 'tee/boundary/check-loader-entropy-proofs.py']),
        ('crypto-buffer-bridge-proof-regressions', [sys.executable, 'tee/boundary/check-crypto-bridge-proofs.py']),
        ('crypto-proof-reuse-checker-tests', [sys.executable, '-m', 'unittest', 'discover',
                                             '-s', 'proof/crypto-reuse', '-p', 'test_*.py']),
        ('curve-proof-reuse-checker-tests', [sys.executable, 'proof/crypto-reuse/curves/test_check.py']),
        ('native-wipe-checker-tests', [sys.executable, '-m', 'unittest', 'discover',
                                       '-s', 'proof/native-wipe', '-p', 'test_*.py']),
        ('assurance-inventory', [sys.executable, 'assurance/check.py', '--self-test']),
        ('crypto-receipt-reduction', [sys.executable, 'proof/crypto-pilot/check.py']),
        ('noise-computational-proof', [sys.executable, 'proof/noise/check.py']),
        ('noise-byte-refinement', [sys.executable, 'proof/noise-refinement/check.py']),
        ('concrete-producer-proof', ['bash', 'tee/producer/verify.sh']),
        ('concrete-producer-proof-regressions', [sys.executable, 'tee/producer/check-proof-regressions.py']),
        ('root-tests', ['cargo', 'test', '--manifest-path', 'Cargo.toml', '--all-features', '--locked', '--offline']),
        ('tee-tests', ['cargo', 'test', '--manifest-path', 'tee/Cargo.toml', '--workspace',
                       '--all-features', '--locked', '--offline']),
        ('crypto-erasure-release', ['cargo', 'test', '--manifest-path', 'tee/Cargo.toml',
                                   '-p', 'confined-tee', '--release', '--locked', '--offline',
                                   '--test', 'crypto_erasure']),
        ('package-tests', [sys.executable, 'tee/nitro/deploy/test_package.py']),
        ('release-tests', [sys.executable, 'tee/release/test_gate.py']),
        ('application-release-tests', [sys.executable, 'tee/release/test_application_release.py']),
    ]
    if platform.system() == 'Linux':
        checks.append(('nsm-tests', ['cargo', 'test', '--manifest-path', 'tee/Cargo.toml',
                                    '-p', 'aws-nitro-enclaves-nsm-api', '--locked', '--offline']))
    # These validate eleven wrapper instances per target. Neither certificate
    # covers the linked Nitro service or a different architecture.
    checks.extend((name, [sys.executable, f'proof/{name}/check.py']) for name in APPLICATION_PROOFS)
    if (platform.system(), platform.machine()) == ('Darwin', 'arm64'):
        checks.append(('compiler-instruction-pilot', [sys.executable, 'proof/compiler-pilot/check.py']))
    if (platform.system(), platform.machine()) in (('Darwin', 'arm64'), ('Linux', 'aarch64')):
        checks.append(('compiler-linux-arm64-pilot', [sys.executable, 'proof/compiler-pilot/check.py',
                       '--target', 'aarch64-unknown-linux-musl', '--output', 'target/compiler-linux-arm64-pilot']))
        checks.append(('service-machine-refinement', [sys.executable, 'proof/machine/check.py',
                       '--check-default-build', '--output', 'target/service-machine']))
    if (platform.system(), platform.machine()) in (('Darwin', 'arm64'), ('Linux', 'aarch64'),
                                                  ('Linux', 'arm64')):
        # The default checker freshly builds the actual Linux ARM64 service and
        # proves the extracted helper/adapter. Never accept a supplied artifact.
        checks.append(('native-wipe-machine-proof', [sys.executable, 'proof/native-wipe/check.py']))
    if real_model:
        checks.append(('encrypted-model-test', ['cargo', 'test', '--manifest-path', 'tee/Cargo.toml',
                      '-p', 'confined-nitro', '--release', '--all-features', '--locked', '--offline',
                      '--test', 'session', MODEL_TEST, '--', '--exact', '--ignored',
                      '--format', 'pretty', '--color', 'never']))
    return checks


def build_command(target):
    if target not in TARGETS:
        raise ValueError('unsupported release target')
    return ['cargo', 'build', '--manifest-path', 'tee/Cargo.toml', '-p', 'confined-nitro',
            '--release', '--locked', '--offline', '--no-default-features', '--features', 'service',
            '--target', target, '--bin', 'nitro-service', '--bin', 'nitro-relay',
            '--message-format=json']


def compiled_units(log):
    units = []
    for line in Path(log).read_text().splitlines():
        if not line.startswith('{'):
            continue
        item = json.loads(line)
        if item.get('reason') == 'compiler-artifact':
            units.append({'package_id': item['package_id'], 'target': item['target']['name'],
                          'kind': item['target']['kind'], 'features': item['features'],
                          'profile': item['profile']})
    for name in ('nitro-service', 'nitro-relay'):
        matching = [u for u in units if u['target'] == name and u['kind'] == ['bin']]
        if len(matching) != 1 or matching[0]['features'] != ['service']:
            raise ValueError('compiled binary feature profile drift: ' + name)
    return units


def validate_check_log(name, path):
    if name != 'encrypted-model-test':
        return
    output = Path(path).read_text()
    # Cargo/libtest returns success when a filter selects zero tests. Require
    # this exact test's execution and one successful summary, not only exit 0.
    patterns = [r'^running 1 test$', '^test ' + re.escape(MODEL_TEST) + r' \.\.\. ok$',
                r'^test result: ok\. 1 passed; 0 failed; 0 ignored; 0 measured; '
                r'\d+ filtered out; finished in [^\n]+$']
    if any(len(re.findall(pattern, output, re.MULTILINE)) != 1 for pattern in patterns):
        raise ValueError('the exact encrypted real-model test must execute and pass once')


def component_evidence(name, path, inputs):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f'{name} did not supply a regular proof receipt')
    raw = path.read_bytes()
    data = json.loads(raw)
    _, boundary_key, input_key = APPLICATION_PROOFS[name]
    if not isinstance(data, dict):
        raise ValueError(f'{name} proof receipt must be a JSON object')
    boundary = data.get(boundary_key, {})
    hashes = data.get(input_key, {})
    if (type(data.get('schema')) is not int or data['schema'] != 1 or not isinstance(boundary, dict)
            or type(boundary.get('verified')) is not int
            or boundary['verified'] < 1 or type(boundary.get('errors')) is not int or boundary['errors'] != 0
            or not isinstance(hashes, dict) or f'proof/{name}/check.py' not in hashes
            or 'tee/boundary/src/lib.rs' not in hashes):
        raise ValueError(f'{name} supplied incomplete proof evidence')
    for source, expected in hashes.items():
        captured = inputs['source']['files'].get(source) or inputs['noise_tools'].get(source)
        if captured is None or expected != captured['sha256']:
            raise ValueError(f'{name} proof input differs from release input: {source}')
    if name in ('signed-report', 'binding-monitor', 'online-oracle'):
        for field, filename in (('cryptoverif_binary_sha256', 'cryptoverif'), ('default_cvl_sha256', 'default.cvl')):
            if data.get(field) != inputs['noise_tools'][f'.tools/formal/cryptoverif2.13/{filename}']['sha256']:
                raise ValueError(f'{name} proof tool differs from release input: {filename}')
    return raw, {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}


def execute_check(name, command, logs, root=ROOT, env=None, inputs=None):
    print('Checking ' + name, flush=True)
    path = logs / (name + '.log')
    if name in APPLICATION_PROOFS:
        output = (logs / (name + '-proof')).resolve()
        output.mkdir(exist_ok=True)
        env = dict(os.environ if env is None else env, ZDR_PROOF_OUTPUT=str(output))
        proof = output / APPLICATION_PROOFS[name][0]
        proof.unlink(missing_ok=True)
    with path.open('wb') as log:
        result = subprocess.run(command, cwd=root, env=env, stdout=log, stderr=subprocess.STDOUT)
    if result.returncode:
        raise ValueError(f'{name} failed ({result.returncode}); see {path}')
    validate_check_log(name, path)
    check = {'name': name, 'command': command, 'exit_code': 0,
              'log': path.name, 'log_record': record(path)}
    if name in APPLICATION_PROOFS:
        raw, check['proof_record'] = component_evidence(name, proof, inputs)
        (logs / (name + '.json')).write_bytes(raw)
    return check


def write_receipt(path, data, private_key=None, public_key=None):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical(data))
    signature = Path(str(path) + '.sig')
    signature.unlink(missing_ok=True)
    if private_key:
        if public_key is None:
            raise ValueError('signing requires an independently pinned verification key')
        subprocess.run(['openssl', 'dgst', '-sha256', '-sign', str(private_key),
                        '-out', str(signature), str(path)], check=True, capture_output=True)
        verify_signature(path, public_key)


def verify_signature(path, public_key):
    if public_key is None:
        raise ValueError('production acceptance requires an operator-pinned public key')
    signature = Path(str(path) + '.sig')
    if not signature.is_file():
        raise ValueError('signed release receipt required')
    # Verify the same immutable bytes that the caller will parse, rather than
    # verifying a pathname and then reopening a possibly replaced receipt.
    raw = Path(path).read_bytes()
    signature_bytes = signature.read_bytes()
    with tempfile.TemporaryDirectory(prefix='receipt-verify-') as directory:
        message, sig = Path(directory) / 'message', Path(directory) / 'signature'
        message.write_bytes(raw)
        sig.write_bytes(signature_bytes)
        result = subprocess.run(['openssl', 'dgst', '-sha256', '-verify', str(public_key),
                                 '-signature', str(sig), str(message)], capture_output=True)
    if result.returncode:
        raise ValueError('release receipt signature does not match pinned key')
    return raw


def read_receipt(path, raw=None):
    if raw is None:
        raw = Path(path).read_bytes()
    def unique(pairs):
        out = {}
        for key, value in pairs:
            if key in out:
                raise ValueError('duplicate JSON receipt key')
            out[key] = value
        return out
    data = json.loads(raw, object_pairs_hook=unique)
    if canonical(data) != raw or data.get('schema') != SCHEMA:
        raise ValueError('unsupported or noncanonical release receipt')
    return data


def validate_build_data(data, current, binaries, logs, root=ROOT):
    if data.get('kind') != 'build' or data.get('inputs') != current:
        raise ValueError('stale source, dependency, toolchain, feature graph or configuration')
    if current['source']['dirty'] or data.get('allow_dirty') is not False:
        raise ValueError('dirty candidates cannot authorize a release')
    target = current['target']
    if data.get('build_command') != build_command(target):
        raise ValueError('build features/flags differ from the release profile')
    expected = required_checks(root, real_model=True)
    checks = data.get('checks', [])
    if [(c.get('name'), c.get('command')) for c in checks] != expected:
        raise ValueError('required security checks were omitted or substituted')
    for check in checks:
        if check.get('exit_code') != 0 or Path(check['log']).name != check['log']:
            raise ValueError('invalid check result')
        if record(logs / check['log']) != check['log_record']:
            raise ValueError('check log changed: ' + check['name'])
        name = check['name']
        validate_check_log(name, logs / check['log'])
        if name in APPLICATION_PROOFS:
            _, observed = component_evidence(name, logs / (name + '.json'), current)
            if check.get('proof_record') != observed:
                raise ValueError(f'{name} archived proof receipt changed')
    build = data.get('build_result', {})
    if (build.get('command') != build_command(target) or build.get('exit_code') != 0
            or build.get('log') != 'release-build.log'
            or record(logs / 'release-build.log') != build.get('log_record')
            or compiled_units(logs / 'release-build.log') != data.get('compiled_units')):
        raise ValueError('build evidence changed or is incomplete')
    if set(binaries) != {'nitro-service', 'nitro-relay'}:
        raise ValueError('both release binaries are required')
    for name, path in binaries.items():
        if record(path) != data.get('binaries', {}).get(name):
            raise ValueError('release binary changed: ' + name)


def validate_build(receipt, public_key, binaries, root=ROOT):
    data = read_receipt(receipt, verify_signature(receipt, public_key))
    current = capture_inputs(root, data.get('inputs', {}).get('target'))
    validate_build_data(data, current, binaries, Path(receipt).parent / 'logs', root)
    return data


RELEASE_FILES = ('service.eif', 'measurements.json', 'client-policy.json', 'nitro-relay',
                 'image/service', 'image/model.bf16', 'image/deployment.json',
                 'image/Dockerfile', 'image/MODEL-LICENSE')


def checked_measurements(measurements):
    # AWS uses the Rust Sha384 Debug spelling in CLI output. Accept only these
    # known spellings, never an arbitrary prefix (e.g. "Sha384-unverified").
    if measurements.get('HashAlgorithm') not in ('Sha384', 'Sha384 { ... }'):
        raise ValueError('expected SHA384 EIF measurements')
    result = {}
    for i in range(3):
        pcr = measurements.get('PCR' + str(i))
        if not isinstance(pcr, str) or not re.fullmatch(r'[0-9a-fA-F]{96}', pcr) or int(pcr, 16) == 0:
            raise ValueError('invalid or debug EIF measurement')
        result['PCR' + str(i)] = pcr.lower()
    return result


def checked_eif_description(description):
    if (description.get('CheckCRC') is not True
            or type(description.get('IsSigned')) is not bool
            or (description['IsSigned'] and description.get('SignatureCheck') is not True)
            or description.get('SignatureCheck') is False):
        raise ValueError('EIF inspection requires a valid CRC and any present signature')
    return checked_measurements(description['Measurements'])


def inspect_eif(directory):
    before = record(directory / 'service.eif')
    description = json.loads(run(EIF_INSPECT_COMMAND, directory))
    checked_eif_description(description)
    if record(directory / 'service.eif') != before:
        raise ValueError('EIF changed while its measurements were inspected')
    return {'command': EIF_INSPECT_COMMAND, 'exit_code': 0,
            'eif': before, 'description': description}


def validate_eif_inspection(directory, inspection):
    if (inspection.get('command') != EIF_INSPECT_COMMAND or inspection.get('exit_code') != 0
            or inspection.get('eif') != record(directory / 'service.eif')):
        raise ValueError('missing or stale inspection of the exact EIF bytes')
    measured = checked_eif_description(inspection['description'])
    expected = checked_measurements(json.loads((directory / 'measurements.json').read_bytes())['Measurements'])
    if measured != expected:
        raise ValueError('actual EIF measurements differ from the packaged PCR policy')


def validate_artifact_relationships(directory, build):
    manifest = json.loads((directory / 'image/deployment.json').read_bytes())
    policy = json.loads((directory / 'client-policy.json').read_bytes())
    measurements = json.loads((directory / 'measurements.json').read_bytes())['Measurements']
    if (record(directory / 'image/service') != build['binaries']['nitro-service']
            or record(directory / 'nitro-relay') != build['binaries']['nitro-relay']
            or record(directory / 'image/model.bf16') != build['model']
            or manifest.get('version') != 1
            or manifest.get('executable_sha256') != build['binaries']['nitro-service']['sha256']
            or manifest.get('model_sha256') != build['model']['sha256']
            or manifest.get('model_bytes') != build['model']['bytes']
            or manifest.get('tokenizer_sha256') != build['inputs']['tokenizer_sha256']
            or policy.get('manifest') != manifest):
        raise ValueError('packaged artifacts do not match the checked build/model/policy')
    for artifact, source in (('image/Dockerfile', 'tee/nitro/deploy/Dockerfile'),
                             ('image/MODEL-LICENSE', 'models/LICENSE-QWEN')):
        approved = build['inputs']['source']['files'][source]
        if record(directory / artifact) != {k: approved[k] for k in ('bytes', 'sha256')}:
            raise ValueError('packaging recipe/license differs from the checked source: ' + source)
    measured = checked_measurements(measurements)
    for i in range(3):
        if policy.get('pcr' + str(i)) != measured['PCR' + str(i)]:
            raise ValueError('invalid or mismatched PCR policy')


def finalize(args):
    directory = args.directory.resolve()
    client = record(args.trusted_client) if args.trusted_client is not None else None
    build = validate_build(args.receipt, args.verification_key,
                           {'nitro-service': directory / 'image/service',
                            'nitro-relay': directory / 'nitro-relay'})
    artifacts = {name: record(directory / name) for name in RELEASE_FILES}
    validate_artifact_relationships(directory, build)
    inspection = inspect_eif(directory)
    validate_eif_inspection(directory, inspection)
    data = {'schema': SCHEMA, 'kind': 'release', 'build': build,
            'build_receipt': record(args.receipt), 'artifacts': artifacts,
            'eif_inspection': inspection,
            'created_utc': datetime.now(timezone.utc).isoformat(),
            'eif_tools': {'nitro-cli': tool_record(['nitro-cli', '--version']),
                          'docker': tool_record(['docker', 'version', '--format',
                                                '{{.Client.Version}} {{.Server.Version}}'])},
            'scope': 'Signed trusted-builder evidence binding reviewed software checks and artifact bytes. EIF reproducibility, measured bootstrap behavior and hardware acceptance remain separate obligations.'}
    if not args.signing_key:
        raise ValueError('final production receipt requires an operator signing key')
    if artifacts != {name: record(directory / name) for name in RELEASE_FILES}:
        raise ValueError('artifacts changed during final validation; receipt was not issued')
    if client is not None:
        if record(args.trusted_client) != client:
            raise ValueError('trusted client changed during final validation')
        data['trusted_client'] = client
    write_receipt(directory / 'release-receipt.json', data,
                  args.signing_key, args.verification_key)


def validate_release(directory, public_key, trusted_client=None):
    """Offline artifact acceptance; the supplied key, never a bundled key, is authority.

    This checks signed build observations. It does not rerun the historical
    toolchain on the consuming machine or claim it independently rebuilt the EIF.
    """
    path = directory / 'release-receipt.json'
    data = read_receipt(path, verify_signature(path, public_key))
    if data.get('kind') != 'release' or set(data.get('artifacts', {})) != set(RELEASE_FILES):
        raise ValueError('incomplete release artifact set')
    if 'trusted_client' in data:
        if trusted_client is None:
            raise ValueError('this release requires the trusted client executable')
        if record(trusted_client) != data['trusted_client']:
            raise ValueError('trusted client differs from the signed release')
    elif trusted_client is not None:
        raise ValueError('this release has no signed trusted client')
    for name in RELEASE_FILES:
        if record(directory / name) != data['artifacts'][name]:
            raise ValueError('release artifact changed: ' + name)
    build = data['build']
    if (build.get('kind') != 'build' or build.get('allow_dirty') is not False
            or build['inputs']['source']['dirty'] or build.get('build_command') !=
            build_command(build['inputs']['target'])):
        raise ValueError('release does not contain a clean approved build profile')
    validate_artifact_relationships(directory, build)
    validate_eif_inspection(directory, data.get('eif_inspection', {}))
    return data


def check_or_build(args):
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    logs = output / 'logs'
    logs.mkdir(exist_ok=True)
    receipt = output / ('build-receipt.json' if args.action == 'build' else 'check-receipt.json')
    # Never leave a previous passing receipt behind after a failed rerun.
    receipt.unlink(missing_ok=True)
    Path(str(receipt) + '.sig').unlink(missing_ok=True)
    target = args.target if args.action == 'build' else None
    if target and (platform.system() != 'Linux' or TARGETS.get(target) != platform.machine()):
        raise ValueError('release builds require a native Linux host of the target architecture')
    if target and (args.allow_dirty or not args.model):
        raise ValueError('release builds require clean sources and the real-model test')
    inputs = capture_inputs(ROOT, target)
    if inputs['source']['dirty'] and not args.allow_dirty:
        raise ValueError('source tree is dirty; commit it or use local check --allow-dirty')
    # Fresh build directory prevents a modified cached executable from being
    # blessed as a newly compiled artifact merely because Cargo reports Fresh.
    cargo_target = Path(tempfile.mkdtemp(prefix='cargo-', dir=output))
    env = dict(os.environ, CARGO_TARGET_DIR=str(cargo_target))
    if args.model:
        env['ZDR_NITRO_TEST_MODEL'] = str(args.model.resolve())
    model = record(args.model) if args.model else None
    checks = [execute_check(name, command, logs, env=env, inputs=inputs)
              for name, command in required_checks(ROOT, bool(args.model))]
    data = {'schema': SCHEMA, 'kind': args.action, 'inputs': inputs,
            'allow_dirty': args.allow_dirty, 'checks': checks, 'model': model,
            'created_utc': datetime.now(timezone.utc).isoformat(),
            'scope': 'Trusted local builder observations; no independent audit, compiler proof, reproducible EIF or hardware guarantee.'}
    if target:
        command = build_command(target)
        data['build_result'] = execute_check('release-build', command, logs, env=env)
        data['build_command'] = command
        data['compiled_units'] = compiled_units(logs / 'release-build.log')
        (output / 'bin').mkdir(exist_ok=True)
        for name in ('nitro-service', 'nitro-relay'):
            shutil.copyfile(cargo_target / target / 'release' / name, output / 'bin' / name)
            (output / 'bin' / name).chmod(0o755)
        data['binaries'] = {name: record(output / 'bin' / name)
                            for name in ('nitro-service', 'nitro-relay')}
    if capture_inputs(ROOT, target) != inputs or (args.model and record(args.model) != model):
        raise ValueError('inputs changed during checks/build; receipt was not issued')
    write_receipt(receipt, data, args.signing_key, args.verification_key)
    print('Wrote ' + str(receipt), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='action', required=True)
    for action in ('check', 'build'):
        p = sub.add_parser(action)
        p.add_argument('--output', type=Path, default=ROOT / 'target' / 'tee-release')
        p.add_argument('--allow-dirty', action='store_true')
        p.add_argument('--model', type=Path)
        p.add_argument('--signing-key', type=Path)
        p.add_argument('--verification-key', type=Path)
        if action == 'build':
            p.add_argument('--target', choices=TARGETS, required=True)
    p = sub.add_parser('validate-build')
    p.add_argument('--receipt', type=Path, required=True)
    p.add_argument('--verification-key', type=Path, required=True)
    p.add_argument('--service', type=Path, required=True)
    p.add_argument('--relay', type=Path, required=True)
    p = sub.add_parser('finalize')
    p.add_argument('--receipt', type=Path, required=True)
    p.add_argument('--directory', type=Path, required=True)
    p.add_argument('--verification-key', type=Path, required=True)
    p.add_argument('--signing-key', type=Path, required=True)
    p.add_argument('--trusted-client', type=Path, help='bind this client executable to the signed release')
    p = sub.add_parser('validate-release')
    p.add_argument('--directory', type=Path, required=True)
    p.add_argument('--verification-key', type=Path, required=True)
    p.add_argument('--trusted-client', type=Path, help='require a signed match for this client executable')
    args = parser.parse_args()
    try:
        if args.action == 'validate-build':
            validate_build(args.receipt, args.verification_key,
                           {'nitro-service': args.service, 'nitro-relay': args.relay})
            print('Release build receipt and exact binaries validated.')
        elif args.action == 'finalize':
            finalize(args)
        elif args.action == 'validate-release':
            validate_release(args.directory, args.verification_key, args.trusted_client)
            print('Signed release artifacts match the operator-pinned key and receipt.')
            if args.trusted_client is not None:
                print('The trusted client executable matches the same signed receipt.')
        else:
            check_or_build(args)
    except (ValueError, OSError, KeyError, subprocess.CalledProcessError) as error:
        parser.exit(1, str(error) + '\n')


if __name__ == '__main__':
    main()
