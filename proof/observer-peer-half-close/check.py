#!/usr/bin/env python3
"""Capture or replay the ordinary observer with independent instrumented loopback peers."""
import argparse
import copy
import importlib.util
import json
import os
from pathlib import Path
import platform
import select
import sys
import tempfile

import capture
from peer import digest, packet, require

HERE = Path(__file__).resolve().parent
NEW = 'proof/observer-peer-half-close'
OLD = 'proof/retained-observer-reader'
SIGNED = 'proof/observer-reference-offers'
FIXED = 'proof/bounded-committed-reader'
PINS = {OLD: 'c33f3907cdcf36ade9bebc65f42f477bb968250b3ef887af76938f6fc5f60da4',
        SIGNED: 'd9d05e91ca257881b2621a4e2c2a369220f2c77d85d6af215b52ef98fe18db0a',
        FIXED: 'a8c26ed8e6cdcc8769ef76a8c97595438834ed84fccce11a2471a32c3249f4c0'}


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check_calls(calls, wires, client):
    require(type(calls) == list and 7 <= len(calls) <= sum(map(len, wires)), 'invalid peer call count')
    rows = iter(calls)
    previous = 0
    for i, wire in enumerate(wires):
        method = 'send' if (i % 2 == 0) == client else 'recv'
        parts = (wire,) if method == 'send' else (wire[:4], wire[4:])
        for part in parts:
            offset = 0
            while offset < len(part):
                row = next(rows, None)
                require(type(row) == list and len(row) == 7, 'missing peer return')
                phase, op, demand, count, sha, before, after = row
                require(phase == i and op == method and demand == len(part) - offset
                        and type(count) is int and 0 < count <= demand, 'different peer phase, operation or demand')
                require(sha == digest(part[offset:offset + count]), 'different peer return bytes')
                require(type(before) is int and type(after) is int and previous <= before <= after,
                        'different peer return order')
                previous = after
                offset += count
    require(next(rows, None) is None, 'extra peer returns')


def checked_custody(row):
    custody, shutdown = row['custody'], row['client_peer']['shutdown']
    hello, rev = custody['handoff'], custody['receiver']
    start, stop = row['observer_bracket']
    key = hello['socket']
    require(type(key['cookie']) is int and key['cookie'] > 0 and type(key['inode']) is int and key['inode'] > 0
            and key == shutdown['socket'] == custody['socket_at_barrier'] == custody['socket_after_observer_return'],
            'different socket custody')
    require(custody['peer_pid'] == hello['pid'] > 0 and hello['fd'] >= 0, 'different endpoint owner')
    endpoints = hello['endpoint']
    require(rev['endpoint'] == {'local': endpoints['remote'], 'remote': endpoints['local']}
            and rev['socket']['cookie'] != key['cookie'] and rev['socket']['inode'] != key['inode'],
            'different inverse observer endpoint')
    relay = row['relay_peer']
    addresses = [*endpoints.values(), *relay['endpoint'].values()]
    require(all(host == '127.0.0.1' and type(port) is int and 0 < port < 65536 for host, port in addresses)
            and relay['endpoint']['local'] == row['relay_listener']
            and len({key['cookie'], rev['socket']['cookie'], relay['socket']['cookie']}) == 3,
            'different loopback endpoint roles')
    require(shutdown['how'] == 1 and type(shutdown['result']) is int and shutdown['result'] == 0,
            'missing successful peer write shutdown')
    require(custody['sender_tcp_state'] in (4, 5) and rev['tcp_state'] == 8
            and rev['poll_events'] & select.POLLRDHUP and rev['fionread'] == 0,
            'missing drained half-closed receiver')
    client_calls, relay_calls = row['client_peer']['calls'], row['relay_peer']['calls']
    require(start <= custody['acquired'] <= client_calls[0][5]
            and client_calls[-1][6] <= shutdown['before'] <= shutdown['after'] <= rev['at']
            and start <= relay_calls[0][5] <= relay_calls[-1][6] <= rev['at']
            and rev['at'] <= stop <= custody['released_after'], 'different custody or receipt barrier order')


def checked(row, bodies, modules, exe):
    observer, tcp, rr, directions, scenario = modules
    wires = list(map(packet, bodies))
    stored = [bytes.fromhex(row['observation'][field]) for field in observer.PAYLOAD_FIELDS]
    require(stored == bodies, 'observer bytes differ from independent peer input')
    # Includes both sockets' observer sends, the actual returned receive slices and the final local zero.
    cuts = rr.receive_cuts(row, observer.PAYLOAD_FIELDS, directions,
                           {tcp.CLIENT: rr.CLIENT_INPUT, tcp.RELAY: rr.RELAY_INPUT}, tcp)
    for who in ('client_peer', 'relay_peer'):
        check_calls(row[who]['calls'], wires, who == 'client_peer')
    checked_custody(row)
    if exe is not None:
        run = rr.program(scenario, wires, cuts, max(map(len, wires)))
        run.run(exe)
        require(run.returned == run.committed == sum(map(len, wires)), 'different fixed-reader byte count')
    return {'phases_checked_at_both_peers': 7, 'total_frame_bytes': sum(map(len, wires)),
            'client_peer_sent': sum(map(len, wires[::2])), 'relay_peer_sent': sum(map(len, wires[1::2])),
            'signed_offer_sha256': digest(bodies[1]), 'shutdown_result': 0, 'observer_state': 'CLOSE_WAIT',
            'observer_fionread': 0, 'observer_rdhup': True, 'final_local_recv': [1, 0],
            'same_peer_open_description_held_past_observer_return': True}


def negatives(row, bodies, modules):
    cases = [
        (['client_peer','shutdown','result'], -1, 'missing successful peer write shutdown'),
        (['custody','socket_after_observer_return','cookie'], 0, 'different socket custody'),
        (['custody','receiver','fionread'], 1, 'missing drained half-closed receiver'),
        (['custody','receiver','poll_events'], 0, 'missing drained half-closed receiver'),
        (['custody','receiver','endpoint','remote',1], 0, 'different inverse observer endpoint'),
        (['custody','released_after'], 0, 'different custody or receipt barrier order'),
        (['relay_peer','calls',-1,4], '00' * 32, 'different peer return bytes'),
        (['client_peer','calls',0,1], 'recv', 'different peer phase, operation or demand'),
    ]
    for keys, value, reason in cases:
        changed = copy.deepcopy(row)
        dest = changed
        for key in keys[:-1]:
            dest = dest[key]
        dest[keys[-1]] = value
        try:
            checked(changed, bodies, modules, None)
        except ValueError as error:
            require(str(error) == reason, 'unexpected control diagnostic')
        else:
            raise ValueError('changed peer or kernel event passed')
    return len(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=HERE.parents[1])
    parser.add_argument('--verus', type=Path, default=os.environ.get('ZDR_VERUS'))
    parser.add_argument('--check', action='store_true')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--record', type=Path, help='capture a fresh public pair in a new file')
    mode.add_argument('--replay-only', action='store_true', help='use the exact checked-in pair without live sockets')
    args = parser.parse_args()
    if args.record and args.check:
        parser.error('--record creates a different public sample')
    if not args.record and not args.verus:
        parser.error('source scripts/env.sh or supply --verus')
    root = args.root.resolve()
    parents = {}
    for name, sha in PINS.items():
        data = (root / name / 'evidence.json').read_bytes()
        require(digest(data) == sha, 'different parent ' + name)
        rec = parents[name] = json.loads(data)
        for file, pin in rec['inputs_sha256'].items():
            require(digest((root / file).read_bytes()) == pin, 'different parent input ' + file)
    sys.path[:0] = [str(root / 'tee/release'), str(root / 'proof/client-session-frames'), str(root / FIXED)]
    import observe_client_session as observer
    import observer_tcp_returns as tcp
    from session_frames import DIRECTIONS
    from replay_cases import Scenario
    rr = load('old_reader_measured', root / OLD / 'check.py')
    peers = load('old_signed_peers', root / SIGNED / 'peers.py')
    original = json.loads((root / SIGNED / 'public-fixture.json').read_bytes())['profiles']
    bodies = {k: rr.peer_bodies(peers, v['generator'], parents[SIGNED]['profiles'][k]) for k, v in original.items()}
    modules = observer, tcp, rr, DIRECTIONS, Scenario

    def fresh():
        require(platform.system() == 'Linux', 'Linux kernel socket APIs required for capture')
        items = {}
        for name, payloads in bodies.items():
            with tempfile.TemporaryDirectory() as tmp:
                items[name] = capture.acquire(Path(tmp), HERE / 'peer.py', payloads, observer, tcp)
        return {'schema':'public-loopback-peer-shutdown-v1', 'host_kernel': platform.release(), 'profiles': items}

    def confirm(bundle, exe):
        require(bundle['schema'] == 'public-loopback-peer-shutdown-v1' and set(bundle['profiles']) == set(bodies),
                'different peer-side archive or missing profile')
        results = {}
        for name, row in bundle['profiles'].items():
            results[name] = checked(row, bodies[name], modules, exe)
            results[name]['semantic_controls'] = negatives(row, bodies[name], modules)
        return results

    if args.record:
        bundle = fresh()
        confirm(bundle, None)
        with args.record.open('x') as out:
            json.dump(bundle, out, separators=(',', ':'), sort_keys=True)
            out.write('\n')
        return
    sample = HERE / 'public-fixture.json'
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        bounded = load('peer_shutdown_bounded', root / FIXED / 'check.py')
        fixed = bounded.verify(root, args.verus.resolve(), work)
        require(fixed == parents[FIXED], 'fixed-reader recompilation changed')
        rows = confirm(json.loads(sample.read_bytes()), work / 'compare')
        if not args.replay_only:
            require(rows == confirm(fresh(), work / 'compare'), 'fresh peer case changed a stable result')
    receipt = {'schema':'qualified-loopback-peer-shutdown-v1',
               'parents_sha256': {name + '/evidence.json': sha for name, sha in PINS.items()},
               'inputs_sha256': {NEW+'/'+p.name: digest(p.read_bytes())
                                 for p in [HERE/'check.py', HERE/'peer.py', HERE/'capture.py', sample]},
               'profiles': rows, 'strict_fixed_reader_obligations': fixed['strict_join'],
               'scope': {'actual_peer_syscall_on_held_socket': True, 'terminal_receiver_queue_measured': True,
                         'earlier_enqueue_instants_measured': False, 'production_capture_records_peer_shutdown': False,
                         'live_attestation_checked': False, 'operator_authorized_session': False,
                         'deployment_probability': None}}
    output = json.dumps(receipt, sort_keys=True, indent=2) + '\n'
    if args.check:
        require(output == (HERE / 'evidence.json').read_text(), 'different peer half-close receipt')
    print(output, end='')


if __name__ == '__main__':
    main()
