#!/usr/bin/env python3
"""Check the selected client's ordinary trust decision for a current, locally signed reference offer."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tee/release'))
import qualify_client_session as session

import root_guard

spec = importlib.util.spec_from_file_location('reference_offers', ROOT / 'proof/measured-reference-offers/check.py')
reference = importlib.util.module_from_spec(spec)
spec.loader.exec_module(reference)
require = reference.require
PARENTS = ('client-approval', 'observed-client-native', 'observer-reference-offers', 'measured-reference-offers')
EXAMPLE = Path('tee/nitro/examples/verify-public-offer')
TEST = 'tests::reference_releases::native_probe::stock_client_root_decision'
CPUS = ('cortex-a53', 'max')
TRACE = re.compile(r'^Trace \d+: [^\[]*\[[0-9a-f]+/([0-9a-f]+)/[0-9a-f]+/[0-9a-f]+\]')
EXPECTED = [*range(0x389894, 0x3898c8, 4), *range(0x3898d8, 0x3898e8, 4), *range(0x389954, 0x389980, 4)]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def prepare(stage):
    # Keep workspace-relative dependencies and example includes. Only two test files differ.
    files = [EXAMPLE / 'tests.rs', EXAMPLE / 'tests/reference_releases.rs']
    replaced = set(files)
    for filename in files:
        replaced.update(filename.parents)
    for directory in sorted(replaced - set(files), key=lambda d: len(d.parts)):
        target = stage / directory
        target.mkdir(exist_ok=True, parents=True)
        for item in (ROOT / directory).iterdir():
            if item.relative_to(ROOT) not in replaced and item.name not in ('.git', 'target', '__pycache__'):
                (target / item.name).symlink_to(item)
    fixture = (ROOT / files[0]).read_text()
    require(fixture.count('NOW as i64') == 2, 'unexpected certificate validity fixture')
    clock = 'std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_secs() as i64'
    (stage / files[0]).write_text(fixture.replace('NOW as i64', clock))
    (stage / files[1]).write_bytes((ROOT / files[1]).read_bytes() + (HERE / 'probe.rs').read_bytes())


def check_trace(path):
    steps = []
    for line in path.read_text().splitlines():
        if line.startswith('Trace '):
            item = TRACE.match(line)
            require(item is not None, 'unrecognized QEMU trace')
            steps.append(int(item[1], 16))
    require(steps == EXPECTED, f'certificate decision path differs: {[hex(pc) for pc in steps]}')
    return len(steps)


def verify(args, out):
    parents = {f'proof/{p}/evidence.json': sha(ROOT / f'proof/{p}/evidence.json') for p in PARENTS}
    previous = json.loads((ROOT / 'proof/observed-client-native/evidence.json').read_bytes())
    measured = json.loads((ROOT / 'proof/measured-reference-offers/evidence.json').read_bytes())
    require(reference.inputs_sha256() == measured['inputs_sha256'], 'measured approval source changed')
    client, qemu = args.client.resolve(strict=True), args.qemu.resolve(strict=True)
    require((sha(client), sha(qemu)) == (previous['client_sha256'], previous['qemu_sha256']), 'native input differs')
    qualification = args.qualification.resolve(strict=True)
    profiles = reference.qualification(qualification)
    for name, row in measured['profiles'].items():
        profile = profiles[name]
        require(all(profile[k] == row[k] for k in ('eif', 'service', 'model', 'pcrs', 'tokenizer_sha256'))
                and profile['boot_components']['kernel'] == row['kernel']
                and profile['client'] == row['trusted_client']
                and profile['client']['sha256'] == previous['client_sha256'], 'different reference artifacts')
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp) / 'stage'
        prepare(stage)
        env = dict(os.environ, ZDR_NATIVE_CLIENT=str(client), ZDR_NATIVE_QEMU=str(qemu),
                   ZDR_NATIVE_PROFILES=str(qualification), ZDR_NATIVE_OUTPUT=str(out))
        command = ['cargo', 'test', '--locked', '--offline', '--manifest-path', str(stage / 'tee/Cargo.toml'),
                   '-p', 'confined-nitro', '--no-default-features', '--features', 'client', '--example',
                   'verify-public-offer', TEST, '--', '--exact', '--nocapture']
        run = subprocess.run(command, cwd=stage, env=env, stdout=subprocess.PIPE, text=True, check=True)
        require(f'test {TEST} ... ok' in run.stdout.splitlines()
                and 'test result: ok. 1 passed; 0 failed;' in run.stdout, 'stock client test did not run')
    rows = {}
    challenges = set()
    for name in reference.PROFILES:
        row = measured['profiles'][name]
        profile = profiles[name]
        cpus = {}
        for cpu in CPUS:
            stem = out / f'{name}-{cpu}'
            facts = json.loads(stem.with_suffix('.json').read_bytes())
            challenge, raw = bytes.fromhex(facts['challenge']), bytes.fromhex(facts['offer'])
            require(len(challenge) == 32 and challenge not in challenges, 'non-distinct observed challenge')
            challenges.add(challenge)
            matched = session.measured_offer(reference.projection(profile), challenge, raw)
            require(matched['approved_report_data'] == facts['report_data']
                    and matched['approved_measurement'] == facts['measurement'] == row['approved_measurement']
                    and matched['deployment_sha256'] == row['deployment_sha256']
                    and facts['pcrs'] == [row['pcrs'][f'PCR{i}'] for i in range(3)]
                    and sha(stem.with_suffix('.policy')) == row['policy_sha256']
                    and 0 < facts['fixture_root_bytes'] != 533, 'different policy, claims or certificate')
            cpus[cpu] = dict(checked_trace_steps=check_trace(stem.with_suffix('.trace')),
                             client_exit_status=1, first_noise_bytes=0, prompt_bytes_consumed=0)
        rows[name] = {**{k: row[k] for k in ('eif', 'service', 'trusted_client', 'model', 'kernel', 'pcrs',
                                               'tokenizer_sha256', 'policy_sha256', 'deployment_sha256')}, 'cpus': cpus}
    guard = root_guard.check(ROOT, client)
    sources = [HERE / 'check.py', HERE / 'probe.rs', HERE / 'root_guard.py', ROOT / 'tee/nitro/src/bin/client.rs']
    return {'schema': 'native-reference-approval-v1', 'parents_sha256': parents,
            'inputs_sha256': {str(p.relative_to(ROOT)): sha(p) for p in sources},
            'root_guard': guard, 'qemu_sha256': sha(qemu), 'profiles': rows, 'guest_challenges_observed': len(challenges),
            'scope': {'local_signature_after_guest_challenge': True, 'original_embedded_aws_root': True,
                      'local_approval_during_observation': True, 'production_release': False,
                      'successful_native_approval': False, 'live_attestation_checked': False}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('client', 'qemu'):
        parser.add_argument('--' + key, type=Path, required=True)
    parser.add_argument('--qualification', type=Path, default=reference.ARCHIVE)
    parser.add_argument('--run-dir', type=Path, help='retain public run data in a new directory')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        out = Path(temp)
        if args.run_dir:
            out = args.run_dir.resolve()
            out.mkdir()
        result = verify(args, out)
    if args.check:
        require(result == json.loads((HERE / 'evidence.json').read_bytes()), 'stable result changed')
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
