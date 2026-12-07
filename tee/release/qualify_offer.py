#!/usr/bin/env python3
"""Capture or reverify a public Nitro offer for an independently validated release."""
import argparse
from contextlib import contextmanager
import hashlib
import json
import math
import os
from pathlib import Path
import re
import secrets
import shutil
import socket
import subprocess
import tempfile
import time
from urllib.parse import urlsplit

import gate
import validate_application_release as release

OFFER_LIMIT = 176 + 12_262  # selected service NSM document limit
ARCHIVE_LIMIT = 65_536
FORMAT = 'fv-zdr-public-offer-v1'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_bounded(path, limit):
    with path.open('rb') as stream:
        data = stream.read(limit + 1)
    if len(data) > limit:
        raise ValueError(f'{path.name} exceeds {limit} bytes')
    return data


def endpoint(relay):
    parsed = urlsplit('//' + relay)
    if (not parsed.hostname or not parsed.port or parsed.username is not None
            or parsed.password is not None or parsed.path or parsed.query or parsed.fragment):
        raise ValueError('expected a relay host and port')
    return parsed.hostname, parsed.port


def remaining(deadline):
    seconds = deadline - time.monotonic()
    if seconds <= 0:
        raise TimeoutError('public offer deadline expired')
    return seconds


def receive_exact(stream, count, deadline):
    parts = bytearray()
    while len(parts) < count:
        stream.settimeout(remaining(deadline))
        chunk = stream.recv(count - len(parts))
        if not chunk:
            raise ValueError('relay closed before completing the public offer')
        parts.extend(chunk)
    return bytes(parts)


def observe(relay, timeout):
    if not math.isfinite(timeout) or timeout <= 0:
        raise ValueError('timeout must be positive and finite')
    addr = endpoint(relay)
    deadline = time.monotonic() + timeout
    with socket.create_connection(addr, timeout=remaining(deadline)) as stream:
        challenge = secrets.token_bytes(32)
        issued = int(time.time())
        stream.settimeout(remaining(deadline))
        stream.sendall(len(challenge).to_bytes(4, 'big') + challenge)
        size = int.from_bytes(receive_exact(stream, 4, deadline), 'big')
        if not 176 < size <= OFFER_LIMIT:
            raise ValueError('invalid public offer frame length')
        offer = receive_exact(stream, size, deadline)
        received = int(time.time())
    if issued < 0 or received < issued:
        raise ValueError('trusted collection clock moved outside the observation interval')
    return challenge, issued, received, offer


@contextmanager
def verifier_snapshot(directory, selected, verifier, expected_verifier_sha256=None):
    with tempfile.TemporaryDirectory(prefix='zdr-offer-') as tmp:
        policy = Path(tmp) / 'policy.json'
        binary = Path(tmp) / 'verify-offer'
        policy_bytes = read_bounded(directory / 'client-policy.json', 16_384)
        if sha(policy_bytes) != selected['client_policy_sha256']:
            raise ValueError('signed client policy changed before offer verification')
        policy.write_bytes(policy_bytes)
        shutil.copyfile(verifier, binary)
        binary.chmod(0o500)
        verifier_sha = gate.digest(binary)
        if expected_verifier_sha256 is not None and verifier_sha != expected_verifier_sha256:
            raise ValueError('offer verifier snapshot differs from the independently selected SHA-256')
        yield binary, policy, verifier_sha


def verify_public_offer(binary, policy, policy_sha, challenge, received, offer):
    cmd = [binary, policy, challenge.hex(), str(received)]
    try:
        result = subprocess.run(cmd, input=offer, capture_output=True, timeout=60)
    except subprocess.TimeoutExpired as error:
        raise ValueError('public offer verification timed out') from error
    if result.returncode:
        raise ValueError('Nitro offer verifier rejected the offer')
    # Check that the helper answered for the exact input, key, limits, policy and time.
    expected = dict(version=1, challenge=challenge.hex(), verification_time=received,
                    offer_sha256=sha(offer), policy_sha256=policy_sha, responder_key=offer[4:36].hex(),
                    max_request_bytes=int.from_bytes(offer[164:168], 'big'),
                    max_response_bytes=int.from_bytes(offer[168:172], 'big'))
    if gate.canonical(json.loads(result.stdout)) != gate.canonical(expected):
        raise ValueError('offer verifier result does not identify this observation')
    return expected


def publish_new(path, data):
    temp = None
    try:
        with tempfile.NamedTemporaryFile(dir=path.parent, prefix='.offer-', delete=False) as file:
            temp = Path(file.name)
            file.write(data)
            file.flush()
            os.fsync(file.fileno())
        os.link(temp, path)
    finally:
        if temp is not None:
            temp.unlink(missing_ok=True)


def release_identity(selected):
    return {k: selected[k] for k in ('signed_release_sha256', 'client_policy_sha256', 'service_profile')}


def capture(directory, selected, verifier, relay, path, timeout, *, expected_verifier_sha256=None):
    # Refuse an existing destination before consuming a one-request enclave.
    if not path.parent.is_dir() or os.path.lexists(path):
        raise ValueError('capture requires a new archive path in an existing directory')
    with verifier_snapshot(directory, selected, verifier, expected_verifier_sha256) as (binary, policy, verifier_sha):
        challenge, issued, received, offer = observe(relay, timeout)
        checked = verify_public_offer(binary, policy, selected['client_policy_sha256'], challenge, received, offer)
    archive = dict(format=FORMAT, release=release_identity(selected), capture_verifier_sha256=verifier_sha,
                   relay=relay, challenge=challenge.hex(), issued_at=issued, received_at=received, offer=offer.hex())
    data = gate.canonical(archive)
    if len(data) > ARCHIVE_LIMIT:
        raise ValueError('public offer archive exceeds its size limit')
    publish_new(path, data)
    return dict(archive_sha256=sha(data), release=archive['release'], approved_offer=checked,
                capture_verifier_sha256=verifier_sha, capture_verifier_pin_checked=expected_verifier_sha256 is not None,
                scope='Separate challenge and signed public offer.')


def replay(directory, selected, verifier, path, expected_sha, *, expected_verifier_sha256=None):
    data = read_bounded(path, ARCHIVE_LIMIT)
    if not re.fullmatch('[0-9a-f]{64}', expected_sha) or sha(data) != expected_sha:
        raise ValueError('archive differs from the independently retained digest')
    archive = json.loads(data)
    fields = {'format', 'release', 'relay', 'challenge', 'issued_at', 'received_at', 'offer', 'capture_verifier_sha256'}
    if (not isinstance(archive, dict) or set(archive) != fields or gate.canonical(archive) != data
            or archive['format'] != FORMAT or archive['release'] != release_identity(selected)):
        raise ValueError('public offer archive format or selected release differs')
    issued, received = archive['issued_at'], archive['received_at']
    if type(issued) is not int or type(received) is not int or not 0 <= issued <= received < 2**64:
        raise ValueError('invalid observation interval')
    if not isinstance(archive['relay'], str):
        raise ValueError('invalid recorded relay')
    endpoint(archive['relay'])
    for key in ('challenge', 'capture_verifier_sha256'):
        if not isinstance(archive[key], str) or not re.fullmatch('[0-9a-f]{64}', archive[key]):
            raise ValueError(f'invalid {key} in archive')
    encoded = archive['offer']
    if (not isinstance(encoded, str) or not 2 * 176 < len(encoded) <= 2 * OFFER_LIMIT
            or len(encoded) % 2 or not re.fullmatch('[0-9a-f]+', encoded)):
        raise ValueError('invalid archived public offer encoding')
    with verifier_snapshot(directory, selected, verifier, expected_verifier_sha256) as (binary, policy, verifier_sha):
        checked = verify_public_offer(binary, policy, selected['client_policy_sha256'],
                                      bytes.fromhex(archive['challenge']), received, bytes.fromhex(encoded))
    return dict(archive_sha256=expected_sha, release=archive['release'], approved_offer=checked,
                capture_verifier_sha256=archive['capture_verifier_sha256'], replay_verifier_sha256=verifier_sha,
                replay_verifier_pin_checked=expected_verifier_sha256 is not None,
                scope='Separate signed offer at the historical observation time.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='mode', required=True)
    for mode in ('capture', 'replay'):
        sub = modes.add_parser(mode)
        sub.add_argument('--directory', type=Path, required=True, help='operator-signed release directory')
        sub.add_argument('--verification-key', type=Path, required=True)
        sub.add_argument('--trusted-client', type=Path, required=True)
        sub.add_argument('--service-profile', choices=('original', 'framed'), required=True)
        sub.add_argument('--offer-verifier', type=Path, required=True, help='public offer verifier from a trusted build')
        sub.add_argument('--expected-verifier-sha256', help='independently trusted SHA-256 of the verifier executable for this invocation')
        sub.add_argument('--archive', type=Path, required=True)
        if mode == 'capture':
            sub.add_argument('--relay', required=True, metavar='HOST:PORT')
            sub.add_argument('--timeout', type=float, default=60)
        else:
            sub.add_argument('--expected-sha256', required=True, help='archive digest from a trusted independent record')
    args = parser.parse_args()
    try:
        selected = release.validate(args.directory, args.verification_key, args.trusted_client,
                                    args.service_profile, verify_eif_payloads=True)
        if args.mode == 'capture':
            result = capture(args.directory, selected, args.offer_verifier, args.relay, args.archive, args.timeout,
                             expected_verifier_sha256=args.expected_verifier_sha256)
        else:
            result = replay(args.directory, selected, args.offer_verifier, args.archive, args.expected_sha256,
                            expected_verifier_sha256=args.expected_verifier_sha256)
    except (ValueError, KeyError, TypeError, OSError) as error:
        parser.exit(1, str(error) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
