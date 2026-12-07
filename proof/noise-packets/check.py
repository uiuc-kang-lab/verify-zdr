#!/usr/bin/env python3
"""Replay the public Noise packet game and the production byte correspondence."""
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from prepare_packets import NOISE, generate

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = Path(os.environ.get('ZDR_PROOF_OUTPUT', ROOT / 'target/noise-packets'))
spec = importlib.util.spec_from_file_location('noise_checks', NOISE / 'check.py')
noise = importlib.util.module_from_spec(spec)
spec.loader.exec_module(noise)
ARGS = noise.CONTEXT_ARGS
TARGETS = dict(noise.CONTEXT_TARGETS, receipt=(
    f'inj-event(issued_receipt({ARGS}, observed)) ==> (inj-event(sent_msg_responder({ARGS})) '
    '&& (observed = packet_frame(receipt_digest(ciphertext))))'))
MODEL_CONTROLS = {
    'receipt-leaks-plaintext': (
        'out(c_client_receipt, wire_receipt)', 'out(c_client_receipt, plaintext_data_rcvd)',
        {'bit_secrecy'}),
    'receipt-for-empty': (
        'let wire_receipt = packet_frame(receipt_digest(ciphertext_data_rcvd)) in',
        'let wire_receipt = packet_frame(receipt_digest(empty_bitstring)) in',
        {'bit_secrecy', 'receipt'}),
}
RUST_CONTROLS = {
    'reversed-handshake': ('public+tag }','tag+public }'),
    'receipt-for-empty': ('{ D::digest(received)@ }','{ D::digest(Seq::empty())@ }'),
    'extra-counter-on-wire': ('Export::Record {ciphertext}=>packet_frame(ciphertext),',
                              'Export::Record {ciphertext}=>packet_frame(seq![0u8]+ciphertext),'),
    'zero-hides-length': ('Seq::new(bytes.len(),|i:int| 0u8)', 'Seq::empty()'),
}


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f'Expected one source anchor: {old}')
    return source.replace(old, new)


def model_proof(name, source):
    directory = OUT / name
    directory.mkdir(exist_ok=True)
    model = directory / 'game.cv'
    artifact = directory / 'proof.txt'
    model.write_text(source)
    artifact.unlink(missing_ok=True)
    record = noise.run([noise.TOOL, '-lib', noise.LIBRARY.with_suffix(''), '-o', directory,
                        '-oproof', artifact, model], directory / 'run.log')
    record.update(model_sha256=noise.digest(model), artifact_sha256=noise.digest(artifact))
    return record, artifact.read_text()


def rust(root, name, *, full):
    log = OUT / f'{name}.log'
    flags = ['--no-cheating'] if full else ['--verify-only-module', 'packet_game']
    # The launcher selects the same platform and Rust toolchain as the normal boundary gate.
    cmd = ['bash', '-c', 'source scripts/env.sh && exec "$ZDR_VERUS" "$@"', 'verus',
           '--crate-type', 'lib', '--triggers-mode', 'silent', *flags, str(root / 'lib.rs')]
    with log.open('w') as stream:
        result = subprocess.run(cmd, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT, timeout=300)
    output = log.read_text()
    summary = re.search(r'^verification results:: (\d+) verified, (\d+) errors?', output, re.M)
    if not summary or int(summary[1]) < 1:
        raise ValueError(f'Missing Verus proof summary: {log}')
    if full:
        if result.returncode or summary[2] != '0' or 'partial verification' in output:
            raise ValueError(f'Full Verus verification failed: {log}')
    else:
        if (not result.returncode or summary[2] == '0' or 'packet_game.rs:' not in output
                or not re.search(r'error: (assertion failed|postcondition not satisfied|precondition not satisfied)', output)
                or re.search(r'rlimit|timed? ?out|timeout|resource limit|error\[E', output, re.I)):
            raise ValueError(f'Mutant did not fail a substantive packet proof: {log}')
    return {'verified': int(summary[1]), 'errors': int(summary[2]), 'log_sha256': noise.digest(log)}


def fingerprint():
    result = noise.fingerprint()
    for p in [HERE / 'check.py', HERE / 'prepare_packets.py', ROOT / 'tee/nitro/src/protocol.rs', ROOT / 'scripts/bootstrap.sh']:
        result[str(p.relative_to(ROOT))] = noise.digest(p)
    return result


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    receipt = OUT / 'check-receipt.json'
    receipt.unlink(missing_ok=True)
    os.environ.setdefault('RUST_MIN_STACK', '67108864')
    for p in [noise.LIBRARY, NOISE / 'upstream/NK-PRFODH.cv']:
        rel = str(p.relative_to(ROOT))
        if noise.digest(p) != noise.LOCK['reference_hashes'][rel]:
            raise ValueError(f'Pinned CryptoVerif input changed: {rel}')
    cv_version = subprocess.check_output([noise.TOOL, '-help'], text=True).splitlines()[0]
    if not cv_version.startswith('Cryptoverif 2.13.'):
        raise ValueError(f'Unexpected CryptoVerif: {cv_version}')
    verus_version = subprocess.check_output(['bash', '-c', 'source scripts/env.sh && "$ZDR_VERUS" --version'],
                                            cwd=ROOT, text=True)
    pins = re.findall(r'^verus_version=([^\s]+)$', (ROOT / 'scripts/bootstrap.sh').read_text(), re.M)
    if len(pins) != 1 or ('Version: ' + pins[0] + '\n') not in verus_version:
        raise ValueError(f'Unexpected Verus: {verus_version}')
    before = fingerprint()
    source = generate()
    print('Proving the public packet and receipt game', flush=True)
    positive, output = model_proof('positive', source)
    positive['queries'] = noise.require_complete(output, TARGETS)
    positive['checker_controls'] = noise.reject_output_mutations(output, TARGETS)
    aliases = dict(re.findall(r'^RESULT (time_\d+) = (.+)$', output, re.M))
    used = set(re.findall(r'\btime_\d+\b', ' '.join([*positive['queries'].values(), *aliases.values()])))
    if not aliases or used - aliases.keys():
        raise ValueError('Missing running-time definitions from the probability bounds')
    positive['time_aliases'] = aliases
    controls = {}
    for name, (old, new, missing) in MODEL_CONTROLS.items():
        print(f'Checking CryptoVerif mutation {name}', flush=True)
        record, altered = model_proof(name, replace_once(source, old, new))
        proved = noise.proven_targets(altered, TARGETS)
        failures = [l for l in altered.splitlines() if l.startswith('RESULT Could not prove ')]
        if (set(proved) != set(TARGETS)-missing or len(failures) != 1
                or any(TARGETS[k] not in failures[0] for k in missing)
                or 'All queries proved.' in altered or '\nError:' in altered):
            raise ValueError(f'CryptoVerif mutation failed to reach expected queries: {name}')
        record['unproved'] = sorted(missing)
        controls[name] = record
    crate = ROOT / 'tee/boundary/src'
    print('Verifying the full boundary crate', flush=True)
    verified = rust(crate, 'verus', full=True)
    rust_controls = {}
    for name, (old, new) in RUST_CONTROLS.items():
        print(f'Checking Verus mutation {name}', flush=True)
        with tempfile.TemporaryDirectory(prefix='zdr-noise-packets-') as temp:
            copied = Path(temp) / 'src'
            shutil.copytree(crate, copied)
            path = copied / 'packet_game.rs'
            path.write_text(replace_once(path.read_text(), old, new))
            rust_controls[name] = rust(copied, 'verus-'+name, full=False)
    if fingerprint() != before:
        raise ValueError('Inputs changed during replay')
    receipt.write_text(json.dumps({'schema': 1, 'cryptoverif': cv_version, 'verus_version': verus_version,
        'source_sha256': before, 'packet_game': positive, 'cryptoverif_mutations': controls,
        'boundary_verification': verified, 'verus_mutations': rust_controls}, indent=2, sort_keys=True)+'\n')
    print(f'4 computational queries proved, {verified["verified"]} boundary obligations verified, '
          f'{len(controls)} CryptoVerif and {len(rust_controls)} Verus mutations rejected. '
          f'Receipt: {os.path.relpath(receipt, ROOT)}', flush=True)


if __name__ == '__main__':
    try:
        main()
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        sys.exit(f'Packet assurance check failed: {error}')
