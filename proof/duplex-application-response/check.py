#!/usr/bin/env python3
"""Check the application response against both endpoint executions."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import tempfile

from stage import HERE, ROOT, SESSION, PARENT, once, session, sha, stage
from replay import PINS, SNOW, replay

ERASURE = ROOT / 'proof/offer-verifier-queries/erasure.py'
CONTROLS = (
    ('drop the framing length on the relay stream', 'three',
     'frame(frames.first()) + pack(frames.skip(1))', 'frames.first() + pack(frames.skip(1))'),
    ('ignore the last receipt frame', 'four',
     '==frame(a)+frame(b)+frame(c)+frame(d),', '==frame(a)+frame(b)+frame(c),'),
    ('permit an unequal receive segment', 'completed',
     'client_rx_after.skip(client_rx.len() as int)==server_tx_after.skip(server_tx.len() as int),',
     'client_rx_after.skip(client_rx.len() as int).len()==server_tx_after.skip(server_tx.len() as int).len(),'),
    ('assume compatibility in the opposite reply direction', 'completed',
     'compatible(e.transport,h.receive,e.response_cipher),', 'compatible(h.receive,e.transport,e.response_cipher),'),
)


def executable(lib):
    erasure = runpy.run_path(str(ERASURE))
    original = ROOT / 'tee/boundary/src/effects.rs'
    body = erasure['body']
    erase = erasure['erase']
    left = erase(body(original.read_text(), 'serve'))
    right = erase(body(lib.with_name('effects.rs').read_text(), 'serve'))
    if left != right:
        raise ValueError('different ordinary service body')
    return hashlib.sha256('\n'.join(left).encode()).hexdigest()


def mutations(lib, flags, work):
    target = lib.with_name('duplex_response.rs')
    positive = target.read_text()
    controls = {}
    for name, function, old, new in CONTROLS:
        target.write_text(once(positive, old, new))
        try:
            code, out = session['capture']([*flags, '--verify-only-module', 'duplex_response',
                                            '--verify-function', '*' + function, lib], work, ok=False)
        finally:
            target.write_text(positive)
        diagnostics = re.findall(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)$', out, re.M)
        if (not code or not diagnostics or not re.search(r'duplex_response\.rs:\d+:\d+', out)
                or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?', out)
                or re.search(r'error\[E|time.?out|timed out|resource limit|rlimit', out, re.I)):
            raise ValueError('expected a semantic rejection for ' + name + '\n' + out)
        controls[name] = {'function': function, 'errors': sorted(set(diagnostics))}
    return controls


def flags(verus):
    return [verus, '--crate-type', 'lib', '--crate-name', 'confined_boundary',
            '--num-threads', '1', '--rlimit', '60', '--triggers-mode', 'silent']


def check(verus, work):
    lib = stage(work)
    receipt = json.loads((SESSION / 'evidence.json').read_bytes())
    for name, expected in receipt['tools_sha256'].items():
        if sha(verus.parent / name) != expected:
            raise ValueError('different verification tool ' + name)
    count = session['strict']([*flags(verus), '--no-cheating', lib], work)
    controls = mutations(lib, flags(verus), work)
    archive = replay()
    files = [SESSION / 'check.py', ERASURE, ROOT / 'tee/boundary/src/effects.rs',
             ROOT / 'tee/boundary/src/composition.rs', ROOT / 'tee/boundary/src/server.rs',
             *[p for p in HERE.iterdir() if p.suffix in ('.rs', '.md', '.py')]]
    return {
        'schema': 1, 'parents_sha256': {'proof/attested-client-session/evidence.json': PARENT, SNOW: PINS[SNOW]},
        'tools_sha256': receipt['tools_sha256'], 'strict_verus_obligations': count, 'semantic_controls': controls,
        'inputs_sha256': {**archive['inputs_sha256'], **{str(p.relative_to(ROOT)): sha(p) for p in files}},
        'staged_modules_sha256': {str(p.relative_to(lib.parent)): sha(p) for p in sorted(lib.parent.rglob('*.rs'))},
        'service_erasure_sha256': executable(lib), 'client_postcondition': 'attested_client_session::delivered',
        'service_entry': 'effects::serve', 'application_theorem': 'duplex_response::completed',
        'client_to_service_frames': ['challenge', 'first', 'request', 'receipt'],
        'service_to_client_frames': ['offer', 'second', 'response'],
        'ordinary_success_on_both_endpoints': True, 'requires_matching_relay_segments': True,
        'requires_directional_noise_agreement': True, 'archive': archive,
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus', type=Path, default=os.environ.get('ZDR_VERUS'))
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if not args.verus:
        parser.error('source scripts/env.sh or provide --verus')
    with tempfile.TemporaryDirectory(prefix='duplex-application-') as tmp:
        report = check(args.verus.resolve(), Path(tmp))
    output = json.dumps(report, indent=2, sort_keys=True) + '\n'
    if args.check:
        if output != (HERE / 'evidence.json').read_text():
            raise ValueError('different duplex application evidence')
        print('matched duplex application evidence')
    else:
        print(output, end='')
