#!/usr/bin/env python3
"""Rebuild the original ARM64 service and replay its finite application theorem."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

PROOF_COMMIT = 'dc395f6466badc323e59243ac4529c3c877eabc0'
SERVICE_ELF = Path('target/aarch64-unknown-linux-musl/release/nitro-service')


def check_checkout(source):
    head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=source, text=True).strip()
    changes = subprocess.check_output(['git', 'status', '--porcelain=v1', '--untracked-files=all'], cwd=source)
    if head != PROOF_COMMIT or changes:
        raise ValueError('expected the clean proof checkout ' + PROOF_COMMIT)


def run_checker(source, script, args, log):
    with log.open('xb') as stream:
        result = subprocess.run([sys.executable, '-B', source / script, *args], cwd=source,
                                stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode:
        raise ValueError(f'{script} exited with status {result.returncode}. See {log}')


def prepare(source, client, model, verus, work):
    check_checkout(source)
    sys.path.insert(0, str(source / 'tee/release'))
    import gate
    import validate_application_release as application

    selection = application.selected_profile('original')
    client_record = gate.record(client)
    if client_record['sha256'] != selection['client_sha256']:
        raise ValueError('stock client differs from the selected full ELF')
    if gate.record(model) != selection['model']:
        raise ValueError('model size or digest differs from the selected weights')

    # A failed or concurrent attempt must never borrow a previous passing result.
    if work.is_relative_to(source):
        raise ValueError('choose an output directory outside the pinned checkout')
    work.mkdir()
    build = work / 'build'
    run_checker(source, 'experiments/static-sha256/rebuild_selected.py',
                ['original', build], work / 'build.log')
    elf = build / SERVICE_ELF
    service = gate.record(elf)
    if service['sha256'] != selection['service_sha256']:
        raise ValueError('fresh build differs from the full service ELF in the proof')

    proof_path = Path(application.STOPPED_ENTROPY_APPLICATION)
    replay = work / 'application-evidence.json'
    run_checker(source, proof_path.with_name('check.py'),
                ['--verus', verus, '--output', replay], work / 'verifier.log')
    raw = replay.read_bytes()
    proof = {'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw)}
    if proof['sha256'] != application.RECEIPTS[str(proof_path)]:
        raise ValueError('fresh application proof receipt differs from the selected receipt')
    evidence = json.loads(raw)
    if (evidence['images']['original'] != service['sha256']
            or evidence['images']['client'] != client_record['sha256']):
        raise ValueError('replayed application theorem selects different binaries')
    check_checkout(source)
    if gate.record(client) != client_record or gate.record(model) != selection['model'] or gate.record(elf) != service:
        raise ValueError('input or rebuilt artifact changed during verification')

    report = {
        'kind': 'unsigned-original-application-check',
        'proof_checkout': PROOF_COMMIT,
        'client': client_record, 'service': service, 'model': selection['model'],
        'service_build_record': gate.record(build / 'artifact-receipt.json'),
        'application_evidence': proof,
        'verified': evidence['strict_no_cheating'],
        'scope': evidence['scope'],
        'whole_application_proved': False,
    }
    pending = work / 'result.pending'
    pending.write_text(json.dumps(report, indent=2) + '\n')
    pending.replace(work / 'result.json')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof-checkout', type=Path, required=True)
    parser.add_argument('--client', type=Path, required=True)
    parser.add_argument('--model', type=Path, required=True)
    parser.add_argument('--verus', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True, help='new directory outside the proof checkout')
    args = parser.parse_args()
    try:
        prepare(args.proof_checkout.resolve(), args.client.absolute(), args.model.absolute(),
                args.verus.resolve(), args.output.resolve())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f'{error}\n')
    print(args.output / 'result.json')


if __name__ == '__main__':
    main()
