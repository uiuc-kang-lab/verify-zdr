#!/usr/bin/env python3
"""Carry both freshly signed reference offers through the observer and reverify the observed bytes."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import peers

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tee/release'))
import observe_client_session as observer
import observer_tcp_returns as tcp
import qualify_client_session as session
from qualify_observer_tcp_returns import collector_sources
from session_frames import DIRECTIONS, check_lengths

PARENT = ROOT / 'proof/measured-reference-offers'
PARENT_SHA = '3d01d178d9fc338571f58bfb670eb9f7457947bcfdd009cb08cd23b4b0bddf87'
spec = importlib.util.spec_from_file_location('reference_offers', PARENT / 'check.py')
reference = importlib.util.module_from_spec(spec)
spec.loader.exec_module(reference)
require = peers.expect


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def cargo_shadow(directory):
    # Only the new integration test target differs in this private Cargo workspace.
    # Keep paths for repository-local dependencies, fixtures and includes.
    def mirror(relative, replace):
        src, dst = ROOT / relative, directory / relative
        dst.mkdir(exist_ok=True, parents=True)
        for item in src.iterdir():
            if item.name not in replace and item.name not in ('.git', 'target', '__pycache__'):
                (dst / item.name).symlink_to(item)

    mirror('.', {'tee'})
    mirror('tee', {'nitro'})
    mirror('tee/nitro', {'tests'})
    mirror('tee/nitro/tests', set())
    with (directory / 'tee/nitro/tests/observer_reference_offers.rs').open('xb') as out:
        out.write((HERE / 'verify_capture.rs').read_bytes())


def rust_test(stage, env, kind, target, name, ignored=False):
    cmd = ['cargo', 'test', '--locked', '--offline', '--manifest-path', str(stage / 'tee/Cargo.toml'),
           '-p', 'confined-nitro', '--no-default-features', '--features', 'client',
           kind, target, name, '--', '--exact']
    if ignored:
        cmd.append('--ignored')
    completed = subprocess.run(cmd, cwd=stage, env=env, stdout=subprocess.PIPE, text=True, check=True)
    require(f'test {name} ... ok' in completed.stdout.splitlines()
            and 'test result: ok. 1 passed; 0 failed;' in completed.stdout,
            f'the expected single Rust test did not run: {name}')


def acquire(name, tmp):
    facts = json.loads((tmp / f'{name}.json').read_bytes())
    approval = facts['approval']
    challenge, signed = bytes.fromhex(approval['challenge']), bytes.fromhex(facts['offer'])
    params = tmp / f'{name}.fixture'
    params.write_text(json.dumps({'challenge': challenge.hex(), 'offer_sha256': approval['offer_sha256']}))
    with peers.relay(challenge, signed) as endpoint:
        seen, log = tcp.observe(HERE / 'peers.py', params, observer.PUBLIC_CASE, endpoint, 12)

    observation = dict(seen)
    for field in observer.PAYLOAD_FIELDS:
        observation[field] = seen[field].hex()
    return {'generator': facts, 'observation': observation, 'tcp_returns': log}


def check_observation(name, profiles, parent, tmp, case):
    stable = reference.joined(name, profiles, tmp)
    require(stable == parent['profiles'][name], 'different reference inputs or approved claims')
    facts = case['generator']
    approval = facts['approval']
    challenge, signed = bytes.fromhex(approval['challenge']), bytes.fromhex(facts['offer'])
    seen = dict(case['observation'])
    for field in observer.PAYLOAD_FIELDS:
        seen[field] = bytes.fromhex(seen[field])
    log = case['tcp_returns']
    payloads = [seen[field] for field in observer.PAYLOAD_FIELDS]
    expected = [challenge, signed, peers.FIRST, peers.SECOND, peers.REQUEST, peers.RESPONSE,
                hashlib.sha256(peers.RESPONSE).digest()]
    require(payloads == expected, 'collected frame payload differs from the peer or the signed offer')
    case = observer.PUBLIC_CASE
    times = [seen['started_at'], seen['phases'][0]['at'], seen['offer_ready_at'],
             *[phase['at'] for phase in seen['phases'][1:]], seen['finished_at']]
    require(times == sorted(times) and seen['answer'] == case['completed_response'],
            'different fixture answer or forwarding chronology')
    sizes = check_lengths([row['length'] for row in seen['phases']],
                          len(case['prompt'].encode()), len(case['completed_response'].encode()))
    frames = []
    for row, direction, size, body in zip(seen['phases'], DIRECTIONS, sizes, payloads, strict=True):
        require(size == len(body), 'different retained or forwarded size')
        frames.append(dict(phase=row['name'], direction=direction, wire_hex=peers.packet(body).hex()))
    replay = tcp.replay(log, frames)
    offer_cut = replay['phases'][1]
    require(offer_cut['receive_socket'] == tcp.RELAY and offer_cut['send_socket'] == tcp.CLIENT
            and sum(offer_cut['header_recv_returns']) == 4
            and sum(offer_cut['payload_recv_returns']) == len(signed)
            and sum(offer_cut['frame_send_returns']) == 4 + len(signed), 'different signed-offer socket cuts')
    eof = {'socket': tcp.CLIENT, 'method': 'recv', 'demand': 1, 'returned': 0}
    require(replay['last_call'] == eof, 'unexpected terminal socket return')
    wrong = bytearray(peers.packet(seen['offer']))
    wrong[-1] ^= 1
    changed = [*frames]
    changed[1] = dict(frames[1], wire_hex=wrong.hex())
    try:
        tcp.replay(log, changed)
    except ValueError as error:
        require('socket-call byte commitment' in str(error), 'wrong reason for altered-offer rejection')
    else:
        raise ValueError('TCP replay accepted different same-length signed-offer bytes')

    measured = session.measured_offer(reference.projection(profiles[name]), seen['challenge'], seen['offer'])
    require(measured['approved_report_data'] == facts['report_data']
            and measured['approved_measurement'] == facts['measurement']
            and measured['document_sha256'] == sha(seen['offer'][176:]), 'measured offer differs from signed claims')
    (tmp / f'{name}.challenge').write_bytes(seen['challenge'])
    (tmp / f'{name}.offer').write_bytes(seen['offer'])
    return {
        'eif_sha256': stable['eif']['sha256'], 'service_sha256': stable['service']['sha256'],
        'approved_measurement': facts['measurement'], 'report_data': facts['report_data'],
        'verification_unix_second': approval['verification_time'], 'phases': [f['phase'] for f in frames],
        'offer_received_on': offer_cut['receive_socket'], 'offer_sent_on': offer_cut['send_socket'],
        'terminal_observer_return': eof,
    }, {
        'offer_sha256': sha(seen['offer']), 'document_sha256': measured['document_sha256'],
        'signed_offer_bytes': len(signed), 'offer_phase': offer_cut, 'total_tcp_returns': replay['total_calls'],
        'calls_and_public_bytes_sha256': replay['calls_and_public_bytes_sha256'],
        'signer_point_sha256': sha(bytes.fromhex(facts['verified_signer_point'])),
    }


def qualify(stage, tmp, qualification, profiles, parent, retained=None):
    tmp.mkdir()
    env = dict(os.environ, ZDR_REFERENCE_QUALIFICATION=str(qualification),
               ZDR_REFERENCE_OFFER_OUTPUT=str(tmp), ZDR_OBSERVER_REFERENCE_INPUTS=str(tmp))
    if retained is None:
        rust_test(stage, env, '--example', 'verify-public-offer', reference.TEST)
        cases = {name: acquire(name, tmp) for name in reference.PROFILES}
    else:
        require(retained['schema'] == 'test-authority-loopback-observations-v1'
                and set(retained['profiles']) == set(reference.PROFILES), 'different public fixture format')
        cases = retained['profiles']
        for name, case in cases.items():
            (tmp / f'{name}.json').write_text(json.dumps(case['generator']))
    rows, details = {}, {}
    for name in reference.PROFILES:
        rows[name], details[name] = check_observation(name, profiles, parent, tmp, cases[name])
    rust_test(stage, env, '--test', 'observer_reference_offers',
              'approve_captured_offers_with_original_fixture_authority', ignored=True)
    require(details['original']['signer_point_sha256'] == details['framed']['signer_point_sha256'],
            'different issuer for the two generated offers')
    return rows, details, {'schema': 'test-authority-loopback-observations-v1', 'profiles': cases}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--qualification', type=Path, default=reference.ARCHIVE,
                        help='full-size two-profile release exercise or its archived wrapper')
    parser.add_argument('--check', action='store_true', help='require equality with the stored stable receipt')
    parser.add_argument('--run-details', type=Path, help='write public, run-specific measurements to a new file')
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--retained-only', action='store_true', help='verify the checked-in exact public pair only')
    modes.add_argument('--record-fixture', type=Path, help='record a new public fixture pair to a new file')
    args = parser.parse_args()
    if args.record_fixture and (args.check or args.run_details):
        parser.error('--record-fixture creates a complete new sample; use it alone')
    parent_bytes = (PARENT / 'evidence.json').read_bytes()
    parent = json.loads(parent_bytes)
    require(sha(parent_bytes) == PARENT_SHA and reference.inputs_sha256() == parent['inputs_sha256'],
            'reference-offer receipt or its checked sources differ')
    inputs = {str(path.relative_to(ROOT)): sha(path.read_bytes()) for path in
              [HERE / 'check.py', HERE / 'peers.py', HERE / 'verify_capture.rs',
               ROOT / 'proof/client-session-frames/session_frames.py']}
    inputs.update({'tee/release/' + name: digest for name, digest in collector_sources().items()})
    qualification = args.qualification.resolve(strict=True)
    profiles = reference.qualification(qualification)
    archived = reference.qualification(reference.ARCHIVE)
    require(all(profiles[name][field] == archived[name][field]
                for name in reference.PROFILES for field in reference.FIELDS),
            'different measured reference artifact identities')
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        stage = tmp / 'stage'
        cargo_shadow(stage)
        if args.record_fixture:
            _, _, generated = qualify(stage, tmp / 'generated', qualification, profiles, parent)
            with args.record_fixture.open('x') as out:
                json.dump(generated, out, separators=(',', ':'), sort_keys=True)
                out.write('\n')
            return
        retained_bytes = (HERE / 'public-fixture.json').read_bytes()
        rows, details, _ = qualify(stage, tmp / 'retained', qualification, profiles, parent, json.loads(retained_bytes))
        if not args.retained_only:
            fresh_rows, details, _ = qualify(stage, tmp / 'fresh', qualification, profiles, parent)
            require(rows == fresh_rows, 'independent new observation changed a stable claim')
    inputs['proof/observer-reference-offers/public-fixture.json'] = sha(retained_bytes)
    result = {'schema': 'observer-local-reference-offers-v1', 'parent_sha256': PARENT_SHA,
              'inputs_sha256': inputs, 'profiles': rows,
              'per_profile_rejections': ['opposite release policy', 'embedded AWS root path',
                                         'same-length changed offer against original TCP commitment'],
              'scope': {'loopback_tcp_framing_fixture': True, 'synthetic_post_offer_frames': True,
                        'freshly_generated_test_authority': True, 'captured_bytes_reverified': True,
                        'release_client_executed': False, 'observed_clock_validated_for_approval': False,
                        'live_attestation_checked': False, 'operator_approval_checked': False}}
    if args.check:
        require(json.loads((HERE / 'evidence.json').read_bytes()) == result, 'stable integration result changed')
    if args.run_details:
        with args.run_details.open('x') as out:
            json.dump(details, out, indent=2, sort_keys=True)
            out.write('\n')
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
