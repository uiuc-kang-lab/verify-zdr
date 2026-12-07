#!/usr/bin/env python3
"""Read the public events at recorded relay boundaries in the honest native session fixtures."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

from setup_population_certificate_data import digest, load_json, natural

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'noise-packets'))
import check_native_relay as native

RELAY = native.HERE / 'native_relay_evidence.json'
CASES = {'honest': native.SHORT, 'model-answer': native.MODEL}
PHASES = ('first', 'second', 'request', 'response', 'receipt')


def tokens(schedule, case):
    """Expand only completed host reads and completed relay sendall groups, in archive order."""
    if case not in CASES:
        raise ValueError('expected an honest native fixture')
    relay = schedule['relay']
    native.relay_input(relay, case)  # frozen checks for the record schema and chronological addressing
    frames, events = {}, []
    for record in relay:
        phase = record['phase']
        sender, receiver = ('service', 'client') if phase in ('second', 'response') else ('client', 'service')
        if 'read' in record:
            lane = record['read']
            frame = bytes.fromhex(record['frame'])
            if len(frame) < 4 or int.from_bytes(frame[:4], 'big') != len(frame) - 4:
                raise ValueError('recorded relay read differs from its four-byte frame length')
            if sha256(frame).hexdigest() != schedule['peers'][lane]['frame_sha256'][phase]:
                raise ValueError('recorded relay read differs from its endpoint frame digest')
            frames[lane, phase] = frame
            events.append(dict(kind='read', phase=phase, source=lane+'/'+sender, destination='relay', bytes=frame.hex()))
        else:
            frame = frames[record['from'], phase]
            dest = record['deliver_to'] + '/' + receiver
            offset = 0
            for count in record['write_sizes']:
                if count > len(frame) - offset:
                    raise ValueError('recorded relay write crosses the end of its source frame')
                data = frame[offset:offset + count]
                events.append(dict(kind='write', phase=phase, source='relay', destination=dest, bytes=data.hex()))
                offset += count
            if offset != len(frame):
                raise ValueError('recorded delivery leaves bytes from a completed frame')
    return events


def archived(case, cpu):
    if case not in CASES:
        raise ValueError('unknown native case')
    path = CASES[case]
    binding, raw = load_json(RELAY), load_json(path)
    rel = str(path.relative_to(native.ROOT))
    if (native.sha(path) != binding['input_sha256'][rel] or binding['native_image_sha256'] != native.NATIVE_IMAGES
            or any(raw[k] != v for k, v in native.NATIVE_IMAGES.items())):
        raise ValueError('different native report, program image or model')
    if case not in raw['schedules'].get(cpu, {}):
        raise ValueError('no such recorded CPU and case')
    schedule = raw['schedules'][cpu][case]
    record = binding['schedules'][cpu][case]
    if digest(schedule['relay']) != record['relay_sha256']:
        raise ValueError('native relay order differs from the independently replayed schedule')
    stream = tokens(schedule, case)
    writes = [t for t in stream if t['kind'] == 'write']
    if (len(writes) != record['relay_writes'] or sum(len(t['bytes'])//2 for t in writes) != record['bytes_delivered']
            or len(schedule['relay']) != record['relay_events']):
        raise ValueError('recorded byte or write counts differ from the paired replay')
    return stream


def cut(tokens, stop):
    """Consult the public predicate on the empty prefix and after each observed token."""
    history = []
    if stop(tuple(history)):
        return {'reason': 'public stop', 'events': history}
    for token in tokens:
        history.append(token)
        if stop(tuple(history)):
            return {'reason': 'public stop', 'events': history}
    return {'reason': 'archive exhausted', 'events': history}


def after_writes(phase, destination, n):
    n = natural(n, 'public write count')

    def reached(history):
        return sum(t['kind'] == 'write' and t['phase'] == phase and t['destination'] == destination
                   for t in history) >= n

    return reached


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('case', choices=tuple(CASES))
    parser.add_argument('cpu', choices=('max', 'cortex-a53'))
    parser.add_argument('--after-writes', nargs=3, metavar=('PHASE', 'DESTINATION', 'COUNT'),
                        help='stop at the Nth relay write to the named endpoint in that phase')
    args = parser.parse_args()
    try:
        probe = lambda _h: False
        if args.after_writes:
            phase, endpoint, count = args.after_writes
            if phase not in PHASES or endpoint not in {p+'/'+r for p in native.PROFILES for r in ('client', 'service')}:
                raise ValueError('unknown phase or socket endpoint')
            probe = after_writes(phase, endpoint, int(count))
        result = cut(archived(args.case, args.cpu), probe)
        print(json.dumps(result, sort_keys=True, indent=2))
    except (KeyError, OSError, ValueError) as error:
        parser.exit(1, str(error) + '\n')
