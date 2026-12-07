#!/usr/bin/env python3
"""Replay qualified native relay observations against a shared two-peer Rust/Snow scheduler."""
import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import check_protected_receipt_work as joined
import check_snow_traffic as snow
from check_application_scheduler import check_hash
from check_executable_observer import capture, sha

HERE, ROOT = joined.HERE, joined.ROOT
DECODER = ROOT / 'proof/model-decoder'
SHORT = DECODER / 'interleaved_peers_evidence.json'
MODEL = DECODER / 'interleaved_model_answers_evidence.json'
PROOF = HERE / 'protected_receipt_work_evidence.json'
BACKEND = HERE / 'snow_traffic_evidence.json'
VECTORS = HERE / 'native_relay_vectors.rs'
PROFILES = ('original', 'framed')
SHORT_CASES = ('honest', 'cross-response', 'cross-receipt')
NATIVE_IMAGES = {
    'client_sha256': '4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38',
    'service_sha256': {'original': 'dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d',
                       'framed': 'd6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded'},
    'model_sha256': 'a74093f6d736652f709bbfd39c436c32601125d56c674215a4b67153cf1805e9',
}


def insist(condition, error):
    if not condition:
        raise ValueError(error)


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':'))


def build(work, verus, rustc, cargo):
    work.mkdir(parents=True, exist_ok=True)
    check_hash(PROOF, 'd589d7b87b59f4e31c6b7d624a2fc65979602903a720947971b84340ba587667')
    check_hash(BACKEND, 'd4020298e7fbfb81947f6a7e79f5d4fe16091472793a47c722f2323cd797ad0a')
    proof = json.loads(PROOF.read_bytes())
    for manifest in (proof, json.loads(BACKEND.read_bytes())):
        for filename, digest in manifest['input_sha256'].items():
            check_hash(ROOT / filename, digest)
    staged = joined.stage(work / 'staged')
    for filename, digest in proof['staged_sha256'].items():
        check_hash(staged.with_name(filename), digest)

    lookup = ['-L', f'dependency={verus.parent}', '-L', f'dependency={work}']
    def library(name, src, *deps):
        capture([rustc, '--edition=2021', '--crate-name', name, '--crate-type', 'rlib', '--out-dir', work,
                 *lookup, '--extern', f'vstd={verus.parent}/libvstd.rlib', *deps, src], work)
        return ['--extern', f'{name}={work}/lib{name}.rlib']

    boundary = library('confined_boundary', joined.conversation.service.BOUNDARY / 'lib.rs')
    scheduler = library('application_scheduler', staged, *boundary)
    dummy = library('length_dummy', HERE / 'length_dummy.rs', *boundary)
    # Change only the frozen fixture's deterministic seed and prologue providers.
    game = (HERE / 'snow_traffic.rs').read_text()
    old_seed = '''    let mut h = Sha256::new();
    h.update(role);
    h.update(u64::try_from(context).unwrap().to_be_bytes());
    h.update(u64::try_from(attempt).unwrap().to_be_bytes());
    h.finalize().into()'''
    old_binding = 'let prologue = u64::try_from(call.context).unwrap().to_be_bytes();'
    insist(game.count(old_seed) == 1 and game.count(old_binding) == 2, 'changed Snow fixture seed/prologue anchors')
    game = game.replace(old_seed, '    crate::native_seed(role, context, attempt)')
    game = game.replace(old_binding, 'let prologue = crate::native_seed(b"binding", call.context, 0);')
    (work / 'snow_traffic.rs').write_text(game)
    shutil.copyfile(VECTORS, work / VECTORS.name)
    (work / 'Cargo.toml').write_text(f'''[package]
name = "native-relay-fixture"
version = "0.1.0"
edition = "2021"
[[bin]]
name = "native-relay"
path = "native_relay_vectors.rs"
[dependencies]
curve25519-dalek = {{ version = "=4.1.3", default-features = false }}
sha2 = "=0.10.9"
snow = {{ path = {json.dumps(str(snow.SNOW))}, default-features = false, features = ["default-resolver", "use-chacha20poly1305", "use-curve25519", "use-sha2", "use-getrandom"] }}
''')
    shutil.copyfile(snow.LOCK, work / 'Cargo.lock')
    capture([cargo, 'metadata', '--offline', '--format-version=1'], work)
    selected = snow.dependencies(work / 'Cargo.lock')
    allowed = json.loads(BACKEND.read_bytes())['registry_packages']
    insist(len(selected) == allowed and selected <= snow.dependencies(snow.LOCK), 'different locked registry package set')
    target = work / 'target'
    capture([cargo, 'rustc', '--bin', 'native-relay', '--locked', '--offline', '--release', '--target-dir', target,
             '--', *lookup, *boundary, *dummy, *scheduler], work)
    return target / 'release/native-relay', {
        'verified_scheduler_items_in_referenced_proof': proof['verified_joined_items'],
        'staged_scheduler_sha256': sha(staged), 'staged_snow_game_sha256': sha(work / 'snow_traffic.rs'),
        'registry_packages': len(selected),
    }


def relay_input(relay, case):
    expected = []
    phases = ['first', 'second', 'request', 'response']
    if case != 'cross-response':
        phases.append('receipt')
    for phase in phases:
        expected.extend(('read', lane, phase, None) for lane in (0, 1))
        order = (0, 1) if phase in ('second', 'response') else (1, 0)
        expected.extend(('deliver', lane, phase, 1-lane if case == 'cross-' + phase else lane) for lane in order)
    if case == 'cross-response':
        expected.extend(('eof', lane, None, None) for lane in (0, 1))
    insist(len(expected) == len(relay), 'incomplete native event sequence')
    lines = []
    for event, (kind, lane, phase, source) in zip(relay, expected):
        profile = PROFILES[lane]
        if kind == 'read':
            insist(event.keys() == {'read', 'phase', 'frame'} and event['read'] == profile and event['phase'] == phase,
                   'native read event order')
            frame = bytes.fromhex(event['frame'])
            insist(bool(frame) and frame.hex() == event['frame'], 'noncanonical native frame')
            lines.append(f'read {lane} {phase} {frame.hex()}')
        elif kind == 'deliver':
            insist(event.keys() == {'deliver_to', 'from', 'phase', 'write_sizes'} and event['deliver_to'] == profile
                   and event['phase'] == phase and event['from'] == PROFILES[source], 'native relay direction or order')
            cuts = event['write_sizes']
            insist(isinstance(cuts, list) and cuts and all(type(v) is int and v > 0 for v in cuts), 'invalid relay sizes')
            lines.append(f'deliver {lane} {phase} {source} ' + ','.join(map(str, cuts)))
        else:
            insist(event == {'eof_to_service': profile}, 'incorrect native EOF')
            lines.append(f'eof {lane}')
    return '\n'.join(lines) + '\n'


def replay(executable, case, schedule):
    insist(schedule.keys() == {'peers', 'relay'}, 'unknown schedule fields')
    run = subprocess.run([executable, case], input=relay_input(schedule['relay'], case), capture_output=True,
                         text=True, timeout=30)
    insist(run.returncode == 0, run.stderr)
    peers = {}
    counts = None
    for line in run.stdout.splitlines():
        tag, *fields = line.split()
        if tag == 'peer':
            lane, status, private, failed, verdict, client_sent, client_recv, server_sent, server_recv = fields
            profile = PROFILES[int(lane)]
            insist(profile not in peers and failed in ('0', '1'), 'duplicate or malformed Rust endpoint result')
            peers[profile] = {'client_private_status': None if status == '-' else int(status),
                              'private_response_hex': None if private == '-' else private,
                              'client_authentication_error': failed == '1', 'service_verdict': verdict,
                              'client_socket_bytes': {'sendto': int(client_sent), 'recvfrom': int(client_recv)},
                              'service_socket_bytes': {'sendto': int(server_sent), 'recvfrom': int(server_recv)},
                              'frame_sha256': {}}
        elif tag == 'frame':
            lane, phase, digest = fields
            hashes = peers[PROFILES[int(lane)]]['frame_sha256']
            insist(phase not in hashes, 'duplicate frame hash')
            hashes[phase] = digest
        elif tag == 'counts':
            insist(counts is None and len(fields) == 4, 'duplicate or incomplete Rust counts')
            counts = dict(zip(('bytes_delivered', 'relay_writes', 'scheduler_reads', 'service_receipt_dispatches'),
                              map(int, fields)))
        else:
            raise ValueError('unknown Rust report field')
    insist(peers.keys() == set(PROFILES) and counts is not None, 'missing Rust endpoint results')
    expected = schedule['peers']
    insist(expected.keys() == peers.keys(), 'missing native endpoint results')
    for profile, actual in peers.items():
        insist(actual.keys() == expected[profile].keys(), 'native endpoint field set differs')
        for field, value in actual.items():
            insist(canonical(value) == canonical(expected[profile][field]), f'native {profile} {field} differs')
    cuts = [v for e in schedule['relay'] for v in e.get('write_sizes', [])]
    delivered = sum('deliver_to' in e for e in schedule['relay'])
    insist(counts['bytes_delivered'] == sum(cuts) and counts['relay_writes'] == len(cuts), 'lost native relay cuts')
    # Every qualified relay's second three-byte write crosses its four-byte header.
    insist(counts['scheduler_reads'] == len(cuts) + delivered, 'incorrect header/body refinement')
    insist(counts['service_receipt_dispatches'] == (0 if case == 'cross-response' else 2), 'wrong receipt work count')
    return {**counts, 'relay_events': len(schedule['relay']), 'relay_sha256': hashlib.sha256(canonical(schedule['relay']).encode()).hexdigest(),
            'peers': {name: {k: values[k] for k in ('client_private_status', 'private_response_hex',
                                                      'client_authentication_error', 'service_verdict')}
                      for name, values in peers.items()}}


def controls(executable, schedules):
    results = []
    def reject(name, case, change, error):
        altered = copy.deepcopy(schedules[case])
        change(altered)
        try:
            replay(executable, case, altered)
        except ValueError as exc:
            insist(error in str(exc), f'control {name} failed at the wrong check: {exc}')
            results.append(name)
        else:
            raise ValueError(f'accepted negative observation {name}')

    def change_byte(schedule):
        e = next(e for e in schedule['relay'] if e.get('read') == 'original' and e['phase'] == 'response')
        frame = bytearray.fromhex(e['frame'])
        frame[-1] ^= 1
        e['frame'] = frame.hex()

    def repartition(schedule):
        cuts = schedule['relay'][2]['write_sizes']
        cuts[:3] = [2, 3, 3, 1]  # same nine bytes, different relay writes

    def source_swap(schedule):
        e = next(e for e in schedule['relay'] if e.get('deliver_to') == 'original' and e['phase'] == 'receipt')
        e['from'] = 'original'

    def reorder(schedule):
        trace = schedule['relay']
        trace[2], trace[3] = trace[3], trace[2]

    reject('changed_native_response_tag', 'honest', change_byte, 'native emitted frame mismatch')
    reject('different_partition_same_bytes', 'honest', repartition, 'native relay write cut mismatch')
    reject('reordered_initial_deliveries', 'honest', reorder, 'native relay direction or order')
    reject('uncrossed_receipt_origin', 'cross-receipt', source_swap, 'native relay direction or order')
    reject('invented_private_record_after_auth_failure', 'cross-response',
           lambda s: s['peers']['framed'].update(private_response_hex='02000000000000000001'), 'private_response_hex differs')
    reject('changed_cancelled_status', 'honest', lambda s: s['peers']['original'].update(client_private_status=0),
           'client_private_status differs')
    reject('accepted_crossed_receipt', 'cross-receipt', lambda s: s['peers']['original'].update(service_verdict='ff'),
           'service_verdict differs')
    reject('wrong_service_socket_byte_total', 'honest', lambda s: s['peers']['framed']['service_socket_bytes'].update(sendto=0),
           'service_socket_bytes differs')
    return results


def check_reports(executable, build_info, short_file, model_file):
    result = {'build': build_info, 'schedules': {}, 'native_image_sha256': NATIVE_IMAGES}
    sources = [Path(__file__).resolve(), VECTORS, HERE / 'snow_traffic.rs', HERE / 'check_snow_traffic.py',
               HERE / 'check_protected_receipt_work.py', PROOF, BACKEND, snow.LOCK, DECODER / 'check_interleaved_peers.py']
    result['input_sha256'] = {str(p.relative_to(ROOT)): sha(p) for p in sources}
    for path, evidence, matrix in ((short_file, SHORT, {'max': SHORT_CASES, 'cortex-a53': SHORT_CASES}),
                                   (model_file, MODEL, {'max': ('model-answer',)})):
        # Always record the canonical repository names, even when replaying fresh native outputs supplied via CLI.
        result['input_sha256'][str(evidence.relative_to(ROOT))] = sha(path)
        native = json.loads(path.read_bytes())
        insist(all(native[k] == v for k, v in NATIVE_IMAGES.items()), 'different native binary or weights')
        insist(str((DECODER / 'check_interleaved_peers.py').relative_to(ROOT)) in native['input_sha256'],
               'unidentified native harness')
        for file, digest in native['input_sha256'].items():
            check_hash(ROOT / file, digest)
        insist(native['schedules'].keys() == matrix.keys(), 'missing native CPU schedules')
        for cpu, cases in matrix.items():
            schedules = native['schedules'][cpu]
            insist(schedules.keys() == set(cases), 'missing native case schedules')
            for case in cases:
                result['schedules'].setdefault(cpu, {})[case] = replay(executable, case, schedules[case])
        if evidence == SHORT:
            result['rejected_controls'] = controls(executable, native['schedules']['max'])
        else:
            altered = copy.deepcopy(native['schedules']['max']['model-answer'])
            peer = altered['peers']['original']
            record = bytearray.fromhex(peer['private_response_hex'])
            record[-1] ^= 1
            peer['private_response_hex'] = record.hex()
            try:
                replay(executable, 'model-answer', altered)
            except ValueError as exc:
                insist('original private_response_hex differs' in str(exc), f'wrong model control rejection: {exc}')
                result['rejected_controls'].append('altered_private_answer_same_status_and_length')
            else:
                raise ValueError('accepted altered private model answer')
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus', type=Path, default=os.environ.get('ZDR_VERUS'))
    parser.add_argument('--rustc', default='rustc')
    parser.add_argument('--cargo', default='cargo')
    parser.add_argument('--case-report', type=Path, default=SHORT)
    parser.add_argument('--model-report', type=Path, default=MODEL)
    args = parser.parse_args()
    if not args.verus:
        parser.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory() as directory:
        binary, metadata = build(Path(directory), args.verus.resolve(), args.rustc, args.cargo)
        result = check_reports(binary, metadata, args.case_report, args.model_report)
    print(json.dumps(result, indent=2, sort_keys=True))
