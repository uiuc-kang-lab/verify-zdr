#!/usr/bin/env python3
"""Capture or replay a completed public reference session with the observer's TCP call cuts."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile

import gate
import observe_client_session as ordinary
import observer_tcp_returns as tcp
import qualify_client_session as session
import qualify_offer as offer
import validate_application_release as release

FORMAT = 'fv-zdr-observer-tcp-returns-v1'
# Includes at most MAX_CALLS small typed rows and one bounded v2 session.
LIMIT = session.ARCHIVE_LIMIT + 100 * tcp.MAX_CALLS + 4096


def collector_sources():
    files = [Path(__file__), Path(tcp.__file__), Path(ordinary.__file__), Path(session.__file__), Path(offer.__file__)]
    return {path.name: gate.digest(path) for path in files}


def verified(binary, policy, selected, data, *, check_clock):
    bundle = json.loads(data)
    if (type(bundle) is not dict or set(bundle) != {'format', 'collector_sources_sha256', 'session', 'tcp_returns'}
            or bundle.get('format') != FORMAT or gate.canonical(bundle) != data
            or bundle['collector_sources_sha256'] != collector_sources()):
        raise ValueError('different observer TCP archive format or collector sources')
    if type(bundle['session']) is not dict or bundle['session'].get('format') != session.FORMAT:
        raise ValueError('observer returns need a complete v2 session')
    inner = gate.canonical(bundle['session'])
    if len(inner) > session.ARCHIVE_LIMIT:
        raise ValueError('session in TCP archive exceeds the public session size limit')
    result = session.check_offer(binary, policy, selected, inner, verify_clock_window=check_clock)
    return {**result, 'socket_archive_sha256': hashlib.sha256(data).hexdigest(),
            'collector_sources_sha256': bundle['collector_sources_sha256'],
            'observer_returns': tcp.replay(bundle['tcp_returns'], result['wire_frames'])}


def capture(directory, selected, trusted_client, verifier, verifier_sha, relay, path, timeout):
    if not path.parent.is_dir() or os.path.lexists(path):
        raise ValueError('capture requires a new archive path in an existing directory')
    case = selected['public_reference_case']
    sources = collector_sources()
    with offer.verifier_snapshot(directory, selected, verifier, verifier_sha) as (binary, policy, helper):
        with tempfile.TemporaryDirectory(prefix='zdr-observer-tcp-') as tmp:
            client = Path(tmp) / 'nitro-client'
            release.copy_trusted_client(trusted_client, client, selected)
            observed, trace = tcp.observe(client, policy, case, relay, timeout)
        record = dict(format=session.FORMAT, release=session.identity(selected), relay=relay,
                      capture_verifier_sha256=helper, public_case=case, **observed)
        for field in ordinary.PAYLOAD_FIELDS:
            record[field] = record[field].hex()
        data = gate.canonical({'format': FORMAT, 'collector_sources_sha256': sources,
                               'session': record, 'tcp_returns': trace})
        if len(data) > LIMIT:
            raise ValueError('observer TCP archive exceeds its size limit')
        result = verified(binary, policy, selected, data, check_clock=False)
    offer.publish_new(path, data)
    return result


def replay(directory, selected, verifier, verifier_sha, path, expected_sha, *, check_clock):
    data = offer.read_bounded(path, LIMIT)
    if hashlib.sha256(data).hexdigest() != expected_sha:
        raise ValueError('observer TCP archive differs from independently retained digest')
    with offer.verifier_snapshot(directory, selected, verifier, verifier_sha) as (binary, policy, helper):
        result = verified(binary, policy, selected, data, check_clock=check_clock)
        if result['capture_verifier_sha256'] != helper:
            raise ValueError('capture and replay must use the same pinned offer verifier')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='mode', required=True)
    for mode in ('capture', 'replay'):
        p = modes.add_parser(mode)
        p.add_argument('--directory', required=True, type=Path)
        p.add_argument('--verification-key', required=True, type=Path)
        p.add_argument('--trusted-client', required=True, type=Path)
        p.add_argument('--offer-verifier', required=True, type=Path)
        p.add_argument('--expected-verifier-sha256', required=True)
        p.add_argument('--service-profile', required=True, choices=('original', 'framed'))
        p.add_argument('--archive', required=True, type=Path)
        if mode == 'capture':
            p.add_argument('--relay', required=True, metavar='HOST:PORT')
            p.add_argument('--timeout', type=float, default=3600)
        else:
            p.add_argument('--expected-sha256', required=True, help='independently authenticated entire archive SHA-256')
            p.add_argument('--verify-client-clock-window', action='store_true')
    args = parser.parse_args()
    try:
        selected = release.validate(args.directory, args.verification_key, args.trusted_client, args.service_profile,
                                    verify_eif_payloads=True, verify_eif_bootstrap=True)
        if args.mode == 'capture':
            result = capture(args.directory, selected, args.trusted_client, args.offer_verifier,
                             args.expected_verifier_sha256, args.relay, args.archive, args.timeout)
        else:
            result = replay(args.directory, selected, args.offer_verifier, args.expected_verifier_sha256,
                            args.archive, args.expected_sha256, check_clock=args.verify_client_clock_window)
    except (ValueError, OSError, KeyError, TypeError) as error:
        parser.exit(1, str(error) + '\n')
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
