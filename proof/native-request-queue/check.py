#!/usr/bin/env python3
"""Check native request allocation and write cuts against a verified counter-only relay decision."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import probe

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENTS = {
    'proof/causal-ideal-submission/evidence.json': 'ce64af7d63ca82545168e839aeb68dadbc2b6752d8dad9812dee5480ed691a09',
    'proof/committed-tcp-reader/evidence.json': 'f4c3617e584b7f0668af6f44854e6973f0155c0bfa885bc21f99cf89b7c56108',
    'proof/native-client-record-sites/evidence.json': '4d1a75f82a5382a0e58687e545e4d79b5d31b206e8a3d1011f3132d5608de387',
    'proof/paused-native-client/evidence.json': '49b6a121ce05bd818f2121241e1e5a9c4059af069dcbae949b707e3a3d583963',
}
LINKED = {
    'protocol::encode_request': (0x38ed68, 196, '602f72ee5585a4c9501ca040a1e4fbe393c53fcdd1c99027b4db8e2575701d40'),
    'protocol::request': (0x389ff4, 856, '9c9571708c294a043057b9b7fdeb5c5a9e44a44b5c5e7750587c1a51f8b700be'),
}
PROMPTS = (0, 222, 223, 224, 16384)
CPUS = ('cortex-a53', 'max')
require = probe.require


def sha(path):
    with path.open('rb') as src:
        return hashlib.file_digest(src, 'sha256').hexdigest()


def verifier(verus, work):
    source = (HERE / 'queue.rs').read_text()
    original = (ROOT / 'tee/boundary/src/offer.rs').read_text()
    start = original.index('pub open spec fn word_bytes(')
    require(original[start:original.index('\n}', start) + 2] in source, 'different production word projection')
    binary = work / 'decide'
    common = [str(verus), '--no-cheating', '--num-threads', '1', '--triggers-mode', 'silent']
    result = subprocess.run([*common, '--compile', '-o', binary, HERE / 'queue.rs'],
                            capture_output=True, text=True, check=True)
    require(re.search(r'verification results:: 6 verified, 0 errors', result.stdout + result.stderr),
            'unexpected strict proof result')
    controls = {
        'classify every partial arrival as complete': ('let last = if complete { first } else { high };',
                                                       'let last = first;'),
        'forget the consumed prefix': ('let arrived = consumed + queued;', 'let arrived = queued;'),
        'use the plaintext length digit': ('let digit = (first + 25) / 256;', 'let digit = first / 256;'),
    }
    for label, (old, new) in controls.items():
        require(source.count(old) == 1, 'ambiguous source control')
        mutant = work / 'mutation.rs'
        mutant.write_text(source.replace(old, new))
        result = subprocess.run([*common, mutant], cwd=work, capture_output=True, text=True)
        text = result.stdout + result.stderr
        require(result.returncode != 0 and 'verification results::' in text
                and re.search(r'(assertion failed|postcondition not satisfied)', text), 'unrejected control: ' + label)
    return binary, list(controls)


def check(args, work):
    data = {}
    for path, expected in PARENTS.items():
        require(sha(ROOT / path) == expected, 'different parent: ' + path)
        data[Path(path).parent.name] = json.loads((ROOT / path).read_bytes())
    images = data['committed-tcp-reader']['images']
    require(sha(args.client) == images['client'] == data['paused-native-client']['selected_client_sha256'], 'wrong client')
    tools = {k: sha(getattr(args, k)) for k in ('clang', 'lld', 'qemu')}
    require(tools == data['native-client-record-sites']['tools_sha256'], 'different native tools')
    strict_tools = data['causal-ideal-submission']['tools_sha256']
    require(all(sha(args.verus.parent / name) == pin for name, pin in strict_tools.items()), 'different strict tools')
    require(sha(args.verus) == strict_tools['verus'], 'different verifier')
    dirs = ('model-decoder', 'native-client-record-sites', 'committed-tcp-reader', 'causal-tcp-flight', 'nsm-issuer')
    sys.path[:0] = [str(ROOT / 'proof' / d) for d in dirs]
    import sites
    client = args.client.read_bytes()
    for pc, size, pin in LINKED.values():
        require(hashlib.sha256(sites.code(client, pc, size)).hexdigest() == pin, 'different selected wrapper')
    inherited = data['native-client-record-sites']['runtime_imports_sha256']
    for path, pin in inherited.items():
        require(sha(ROOT / path) == pin, 'different imported native helper: ' + path)
    native_parent = data['native-client-record-sites']
    prior = 'proof/model-decoder/client_application_verdict_evidence.json'
    require(sha(ROOT / prior) == native_parent['parents_sha256'][prior], 'different native fixture ancestry')
    inherited_sources = json.loads((ROOT / prior).read_bytes())['source_inputs_sha256']
    for path, pin in inherited_sources.items():
        require(sha(ROOT / path) == pin, 'different native fixture source: ' + path)
    tcp_inputs = data['committed-tcp-reader']['inputs_sha256']
    for path in ('experiments/static-sha256/client_initiate_record_vectors.S', 'proof/model-decoder/client_second_socket.S',
                 'proof/model-decoder/second_flight_ingress_runtime.S'):
        require(sha(ROOT / path) == tcp_inputs[path], 'different TCP fixture input: ' + path)
    fixture = ROOT / 'proof/observer-reference-offers/public-fixture.json'
    require(sha(fixture) == 'ef2a2e585fd4be627933fb67c38d62efac2cb5761811fadfa56aba467b74df8f',
            'different qualified fixture offers')
    offers = json.loads(fixture.read_bytes())['profiles']
    caps = {}
    for profile in ('original', 'framed'):
        case = offers[profile]['generator']
        offer = bytes.fromhex(case['offer'])
        require(offer[:4] == b'ZTO1' and hashlib.sha256(offer).hexdigest() == case['approval']['offer_sha256'],
                'different retained reference offer')
        caps[profile] = int.from_bytes(offer[164:168], 'big')
        require(caps[profile] == case['approval']['max_request_bytes'] == 16392
                and int.from_bytes(offer[168:172], 'big') == case['approval']['max_response_bytes'] == 61440,
                'different reference channel cap')
    binary, controls = verifier(args.verus, work)
    guest = probe.build(ROOT, work, args.client, args.clang, args.lld)
    rows = {}
    for cpu in CPUS:
        for size in PROMPTS:
            schedules = {name: probe.capture(work, guest, args.qemu, cpu, size, name, binary)
                         for name in ('ordinary', 'early', 'late')}
            require(all(row['socket_writes'] == schedules['ordinary']['socket_writes']
                        and row['request_wire_sha256'] == schedules['ordinary']['request_wire_sha256']
                        for row in schedules.values()), 'emulator holds changed the completed exchange')
            early, late = (schedules[name]['events'] for name in ('early', 'late'))
            require(early[:6] == late[:6], 'different public prefix between native schedules')
            require(late[-1]['counts_only'] == ('64' if size == 16384 else 'wait'), 'wrong counter-only decision')
            case = dict(writes=schedules['ordinary']['socket_writes'],
                        wire_sha256=schedules['ordinary']['request_wire_sha256'],
                        pre_payload=early[:6], early=early[6:], late=late[6:])
            if str(size) in rows:
                require(rows[str(size)] == case, 'different CPU observation')
            rows[str(size)] = case
    for size, value in ((0, 0), (222, 0), (223, 1), (224, 1), (16384, 64)):
        require(rows[str(size)]['early'][0]['relay_third'] == value, 'different boundary digit')
    paths = [fixture, *HERE.glob('*.py'), HERE / 'queue.rs', HERE / 'client.S',
             ROOT / 'proof/committed-tcp-reader/tcp_reader.py', ROOT / 'proof/causal-tcp-flight/loopback.py',
             ROOT / 'proof/nsm-issuer/wire_vectors.py', ROOT / 'proof/native-client-record-sites/sites.py',
             ROOT / 'tee/nitro/src/protocol.rs', ROOT / 'tee/nitro/src/bin/client.rs', ROOT / 'tee/boundary/src/offer.rs',
             ROOT / 'tee/boundary/src/effects.rs', ROOT / 'proof/causal-ideal-submission/header.rs',
             ROOT / 'assurance/security-experiment.md', ROOT / 'experiments/static-sha256/client_initiate_record_vectors.S',
             ROOT / 'proof/model-decoder/client_second_socket.S', ROOT / 'proof/model-decoder/second_flight_ingress_runtime.S',
             ROOT / 'proof/model-decoder/responder-owner-client-layout.json']
    return {
        'schema': 'native-request-queue-v1', 'parents_sha256': PARENTS, 'images': images,
        'inputs_sha256': {str(p.relative_to(ROOT)): sha(p) for p in paths},
        'native_tools_sha256': tools, 'strict_tools_sha256': strict_tools,
        'linked': {k: dict(pc=hex(pc), bytes=n, sha256=h) for k, (pc, n, h) in LINKED.items()},
        'strict_obligations': 6, 'semantic_controls': controls, 'cpus': list(CPUS),
        'reference_request_limits': caps, 'runs': len(CPUS) * len(PROMPTS) * 3, 'cases_by_prompt_length': rows,
        'scope': {'native_entry': 'post-approval Ready', 'native_encoder_and_request_wrapper': True,
                  'relay_counts': 'consumed prefix and FIONREAD on the associated TCP receive socket',
                  'single_request_since_drained_handshake': True, 'approved_body_range': [8, 16392],
                  'earliest_always_known_last_bucket_wire_count': 16388,
                  'fully_arrived_premise_independently_required_for_general_exact_size': True,
                  'trusted_client_registers_given_to_decider': False, 'relay_observes_client_send_completion': False,
                  'clock_and_other_leakage_coupled': False, 'live_approval': False, 'deployment_probability': None},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('client', 'clang', 'lld', 'qemu'):
        parser.add_argument('--' + name, type=Path, required=True)
    parser.add_argument('--verus', type=Path, default=os.environ.get('ZDR_VERUS'))
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.verus is None:
        parser.error('supply --verus or ZDR_VERUS')
    for name in ('client', 'clang', 'lld', 'qemu', 'verus'):
        setattr(args, name, getattr(args, name).resolve(strict=True))
    with tempfile.TemporaryDirectory(prefix='zdr-queue-') as tmp:
        result = check(args, Path(tmp))
    raw = json.dumps(result, indent=2, sort_keys=True) + '\n'
    if args.check:
        require(raw == (HERE / 'evidence.json').read_text(), 'stable observation changed')
    sys.stdout.write(raw)


if __name__ == '__main__':
    main()
