#!/usr/bin/env python3
"""Verify a padded-v1 public offer and, optionally, captured ordered public frame bytes."""
import argparse
import hashlib
import json
from pathlib import Path
import tempfile

import qualify_offer as legacy_offer

PROFILE = 'padded'
LIMITS = (16392, 61440)
CONFIGURATION = hashlib.sha256(b'confined-tee/config/padded-v1\0one-request\0no-resume\0no-early-data\0'
                               b'Noise_NK_25519_ChaChaPoly_SHA256' +
                               b''.join(n.to_bytes(4, 'big') for n in LIMITS)).digest()
WIDTHS = ((32, 32), (177, 176 + 12262), (48, 48), (48, 48), (16421, 16421), (61470, 61470), (32, 32))
NAMES = ('challenge', 'offer', 'first', 'second', 'request', 'response', 'receipt')
MAX_CAPTURE = sum(4 + high for _, high in WIDTHS)


def check_frames(capture, challenge, offer):
    """Check seven length-prefixed public payloads supplied in their observed order."""
    offset = 0
    frames = []
    for name, (low, high) in zip(NAMES, WIDTHS):
        if len(capture) - offset < 4:
            raise ValueError('missing ' + name + ' frame header')
        size = int.from_bytes(capture[offset:offset+4], 'big')
        offset += 4
        if not low <= size <= high or len(capture) - offset < size:
            raise ValueError('invalid padded ' + name + ' payload length')
        frames.append(capture[offset:offset+size])
        offset += size
    if offset != len(capture) or frames[0] != challenge or frames[1] != offer:
        raise ValueError('different challenge, offer or trailing bytes')
    if frames[-1] != hashlib.sha256(frames[-2]).digest():
        raise ValueError('receipt digest does not match response ciphertext')
    return dict(zip(NAMES, map(len, frames)))


def check_identity(raw_policy, raw_offer):
    """Check the selected fixed-cap profile and public fields; signature verification is separate."""
    manifest = json.loads(raw_policy)['manifest']
    expected = b''.join(bytes.fromhex(manifest[key]) for key in ('executable_sha256', 'model_sha256', 'tokenizer_sha256'))
    caps = b''.join(n.to_bytes(4, 'big') for n in LIMITS)
    if not WIDTHS[1][0] <= len(raw_offer) <= WIDTHS[1][1] or raw_offer[:4] != b'ZTO1' or (
        raw_offer[36:164] != expected + CONFIGURATION or raw_offer[164:172] != caps or
        int.from_bytes(raw_offer[172:176], 'big') != len(raw_offer) - 176
    ):
        raise ValueError('offer differs from the selected padded profile or policy fields')


def check_offer(raw_policy, challenge, at, raw_offer, expected_policy_sha256, expected_verifier_sha256, verifier):
    if len(challenge) != 32 or type(at) != int or not 0 <= at < 2**64:
        raise ValueError('invalid challenge or verification time')
    if len(raw_policy) != 675 or legacy_offer.sha(raw_policy) != expected_policy_sha256:
        raise ValueError('unexpected policy identity or size')
    check_identity(raw_policy, raw_offer)
    with tempfile.TemporaryDirectory(prefix='padded-verify-') as name:
        work = Path(name)
        policy = work / 'client-policy.json'
        policy.write_bytes(raw_policy)
        selected = {'client_policy_sha256': expected_policy_sha256}
        if not expected_verifier_sha256:
            raise ValueError('require the independently selected verifier digest')
        with legacy_offer.verifier_snapshot(work, selected, verifier, expected_verifier_sha256) as (exe, snapshot, pin):
            receipt = legacy_offer.verify_public_offer(exe, snapshot, expected_policy_sha256, challenge, at, raw_offer)
    return {'service_profile': PROFILE, 'configuration_sha256': CONFIGURATION.hex(),
            'verifier_sha256': pin, 'offer_receipt': receipt}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--service-profile', required=True, choices=[PROFILE])
    for name in ('policy', 'offer', 'verifier'):
        p.add_argument('--' + name, required=True, type=Path)
    for name in ('expected-policy-sha256', 'expected-verifier-sha256', 'challenge'):
        p.add_argument('--' + name, required=True)
    p.add_argument('--at', type=int, required=True, help='independently selected Unix time')
    p.add_argument('--capture', type=Path, help='optional binary sequence of seven framed public messages')
    args = p.parse_args()
    try:
        wire = legacy_offer.read_bounded(args.offer, WIDTHS[1][1])
        challenge = bytes.fromhex(args.challenge)
        result = check_offer(legacy_offer.read_bounded(args.policy, 675), challenge, args.at, wire,
                             args.expected_policy_sha256, args.expected_verifier_sha256, args.verifier)
        if args.capture:
            result['public_payload_bytes'] = check_frames(legacy_offer.read_bounded(args.capture, MAX_CAPTURE), challenge, wire)
        print(json.dumps(result, sort_keys=True, indent=2))
    except (OSError, ValueError, TypeError, KeyError) as exc:
        p.exit(1, str(exc) + '\n')


if __name__ == '__main__':
    main()
