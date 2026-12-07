#!/usr/bin/env python3
"""Replay independent peer bytes through the compiled fixed reader at the retained observer's receive cuts."""
import argparse
import hashlib
import importlib.util
import json
import os
import subprocess
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
READER = 'proof/bounded-committed-reader'
CAPTURE = 'proof/observer-reference-offers'
# Lifetimes identify the two distinct observer sockets, with their own incoming directions.
CLIENT_INPUT, RELAY_INPUT = 1, 2
PEER_LANES = (CLIENT_INPUT, RELAY_INPUT, CLIENT_INPUT, RELAY_INPUT, CLIENT_INPUT, RELAY_INPUT, CLIENT_INPUT)
PINS = {READER + '/evidence.json': 'a8c26ed8e6cdcc8769ef76a8c97595438834ed84fccce11a2471a32c3249f4c0',
        CAPTURE + '/evidence.json': 'd9d05e91ca257881b2621a4e2c2a369220f2c77d85d6af215b52ef98fe18db0a'}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def peer_bodies(peers, generated, profile):
    # Fixture data available to the endpoints, in their source emission order.
    challenge = hashlib.sha256(('public test challenge: ' + profile['eif_sha256']).encode()).digest()
    signed = bytes.fromhex(generated['offer'])
    require(challenge.hex() == generated['approval']['challenge']
            and digest(signed) == generated['approval']['offer_sha256'], 'different generator inputs')
    return [challenge, signed, peers.FIRST, peers.SECOND, peers.REQUEST,
            peers.RESPONSE, hashlib.sha256(peers.RESPONSE).digest()]


def receive_cuts(case, fields, directions, lanes, tcp):
    # Verify the observer's stored bytes, all returned calls and bracket commitment.
    # Outgoing send rows are checked here only. None is a simulated receive.
    seen = case['observation']
    frames = []
    wires = []
    for phase, field, direction in zip(seen['phases'], fields, directions, strict=True):
        payload = bytes.fromhex(seen[field])
        require(len(payload) == phase['length'], 'different measured frame length')
        wire = len(payload).to_bytes(4, 'big') + payload
        frames.append(dict(phase=phase['name'], direction=direction, wire_hex=wire.hex()))
        wires.append(wire)
    replay = tcp.replay(case['tcp_returns'], frames)
    rows = iter(row for row in case['tcp_returns']['calls'] if row[1] == 'recv')
    cuts = []
    for index, (wire, checked) in enumerate(zip(wires, replay['phases'], strict=True)):
        pos = 0
        for measured_count in checked['header_recv_returns'] + checked['payload_recv_returns']:
            leg, _, demand, count, _, _ = next(rows)
            require(leg == checked['receive_socket'] and count == measured_count, 'different receive ordinal')
            cuts.append((index, lanes[leg], demand, count, wire[pos:pos + count]))
            pos += count
        require(pos == len(wire), 'incomplete observed frame slices')
    leg, _, demand, count, _, _ = next(rows)
    require(leg == tcp.CLIENT and demand == 1 and count == 0 and next(rows, None) is None,
            'different terminal receive')
    cuts.append((None, lanes[leg], demand, count, b''))
    return cuts


def program(scenario, wires, cuts, capacity):
    result = scenario(capacity)
    previous = None
    for phase, lane, demand, count, expected in cuts:
        if phase is None:
            # Witness an admissible close after the last peer commit. Its placement is synthetic.
            result.add('s', lane)
        elif phase != previous:
            result.add('c', PEER_LANES[phase], wires[phase])
        result.add('i', lane, demand)
        if count:
            # Only the recorded count goes into the executable. The separate oracle receives the slice.
            result.add('r', lane, count, 'data', expected)
        else:
            result.add('e', lane)
        previous = phase
    return result


def controls(exe, scenario, wires, cuts, capacity):
    changed = list(wires)
    changed[1] = changed[1][:-1] + bytes([changed[1][-1] ^ 1])
    try:
        program(scenario, changed, cuts, capacity).run(exe)
    except ValueError as error:
        require(str(error) == 'bounded reader disagreed on bytes, count, EOF or capacity',
                'different reason for changed-offer rejection')
    else:
        raise ValueError('changed independent offer reproduced the observed return bytes')

    # Deliberately invalid calls use Lane::apply's checked rejection API.
    # Every retry below confirms the valid input still returns the original bytes.
    lane = cuts[0][1]
    offer_lane = next(row[1] for row in cuts if row[0] == 1)
    test = scenario(capacity)
    test.add('c', lane, wires[0])
    test.add('i', offer_lane, 4)
    test.add('r', offer_lane, 4, 'invalid', apply_only=True)
    test.add('i', lane, 4)
    test.add('r', lane, 5, 'invalid', apply_only=True)
    test.add('r', lane, 4, 'short', output=3, apply_only=True)
    test.add('r', lane, 4, 'data', wires[0][:4])
    test.add('e', offer_lane, expected='invalid', apply_only=True)
    test.add('s', offer_lane)
    test.add('e', offer_lane)
    test.run(exe)
    small = scenario(len(wires[1]) - 1)
    small.add('c', offer_lane, wires[1], 'full', apply_only=True)
    small.add('c', offer_lane, wires[0])
    small.add('i', offer_lane, len(wires[0]))
    small.add('r', offer_lane, len(wires[0]), 'data', wires[0])
    small.run(exe)


def replay(root, exe, parents):
    sys.path.insert(0, str(root / 'tee/release'))
    sys.path.insert(0, str(root / 'proof/client-session-frames'))
    import observe_client_session as observer
    import observer_tcp_returns as tcp
    from session_frames import DIRECTIONS
    from replay_cases import Scenario
    peers = load('retained_fixture_peers', root / CAPTURE / 'peers.py')
    fixture = json.loads((root / CAPTURE / 'public-fixture.json').read_bytes())
    pack = parents[CAPTURE + '/evidence.json']
    profiles = {}
    for name, c in fixture['profiles'].items():
        wires = [peers.packet(body) for body in peer_bodies(peers, c['generator'], pack['profiles'][name])]
        capacity = max(map(len, wires))
        cuts = receive_cuts(c, observer.PAYLOAD_FIELDS, DIRECTIONS, {tcp.CLIENT: CLIENT_INPUT, tcp.RELAY: RELAY_INPUT}, tcp)
        prefix_costs = []
        for n in range(len(cuts) + 1):
            run = program(Scenario, wires, cuts[:n], capacity)
            if n == 0:
                empty = subprocess.run([exe, str(capacity)], input=b'', capture_output=True, check=True, timeout=20)
                require(empty.stdout == b'', 'unexpected event before the initial cut')
                notices = 0
            else:
                notices = run.run(exe)
            unread = run.committed - run.returned
            require(unread >= 0 and run.committed + run.returned == 2 * run.returned + unread,
                    'different finite prefix accounting')
            prefix_costs.append([notices, run.returned, unread])
        controls(exe, Scenario, wires, cuts, capacity)
        profiles[name] = {'phases': list(observer.PHASE_NAMES), 'positive_receives': len(cuts) - 1,
                          'final_local_eof': True, 'signed_offer_sha256': digest(wires[1][4:]),
                          'committed_bytes': run.committed, 'returned_bytes': run.returned,
                          'capacity_per_lane': capacity, 'copy_loop_steps': run.committed + run.returned,
                          'prefixes_notices_returned_unread': prefix_costs}
    return profiles


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=HERE.parents[1])
    parser.add_argument('--verus', type=Path, default=os.environ.get('ZDR_VERUS'), required=not os.environ.get('ZDR_VERUS'))
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    root = args.root.resolve()
    parents = {}
    for path, sha in PINS.items():
        raw = (root / path).read_bytes()
        require(digest(raw) == sha, 'different parent ' + path)
        parents[path] = json.loads(raw)
        for source, expected in parents[path]['inputs_sha256'].items():
            require(digest((root / source).read_bytes()) == expected, 'different input ' + source)
    sys.path.insert(0, str(root / READER))
    bounded = load('retained_bounded_stage', root / READER / 'check.py')
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        checked = bounded.verify(root, args.verus.resolve(), work)
        require(checked == parents[READER + '/evidence.json'], 'compiled fixed-reader result differs')
        profiles = replay(root, work / 'compare', parents)
    result = {'schema': 'retained-observer-fixed-reader-v1', 'parents_sha256': PINS,
              'inputs_sha256': {'proof/retained-observer-reader/check.py': digest(Path(__file__).read_bytes())},
              'strict_fixed_reader_obligations': checked['strict_join'], 'profiles': profiles,
              'negative_controls': ['independent offer byte', 'empty other lane', 'over-demand count',
                                    'short output then retry', 'EOF without half-close', 'undersize lane then retry'],
              'scope': {'captured_actor': 'two loopback TCP sockets of the fixture forwarding observer',
                        'commit_schedule': 'one independent peer frame before first positive receive in its phase',
                        'eof_schedule': 'logical half-close just before the pending final local read',
                        'kernel_backlog_observed': False, 'half_close_observed': False,
                        'uses_observer_sends_as_peer_receipts': False,
                        'release_client_or_live_nitro': False, 'deployment_distribution': None}}
    body = json.dumps(result, indent=2, sort_keys=True) + '\n'
    if args.check:
        require((HERE / 'evidence.json').read_text() == body, 'stable replay result changed')
    print(body, end='')


if __name__ == '__main__':
    main()
