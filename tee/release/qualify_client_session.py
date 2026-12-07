#!/usr/bin/env python3
"""Capture or reverify a pinned client's public reference exchange from one connection."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import tempfile

import gate
import observe_client_session as observer
import qualify_offer as offer
import validate_application_release as release

sys.path.insert(0, str(gate.ROOT / 'proof' / 'client-session-frames'))
from session_frames import DIRECTIONS, check_lengths

LEGACY_FORMAT = 'fv-zdr-observed-client-session-v1'
FORMAT = 'fv-zdr-observed-client-session-v2'
ARCHIVE_LIMIT = 65_536


def identity(selected):
    return offer.release_identity(selected) | {'trusted_client_sha256': selected['trusted_client']['sha256']}


def octets(value, size, label):
    if type(value) is not str or len(value) != 2 * size or not re.fullmatch('[0-9a-f]+', value):
        raise ValueError(f'invalid archived {label}')
    return bytes.fromhex(value)


def second(value):
    if type(value) is not int or not 0 <= value < 2**64:
        raise ValueError('invalid observation second')
    return value


def checked_archive(data, selected):
    archive = json.loads(data)
    fields = {'format', 'release', 'relay', 'capture_verifier_sha256', 'public_case', 'challenge', 'offer',
              'phases', 'started_at', 'offer_ready_at', 'finished_at', 'answer', 'response_ciphertext', 'receipt'}
    if type(archive) is dict and archive.get('format') == FORMAT:
        fields.update(('first_flight', 'second_flight', 'request_ciphertext'))
    if (type(archive) is not dict or set(archive) != fields or gate.canonical(archive) != data
            or archive['format'] not in (FORMAT, LEGACY_FORMAT) or archive['release'] != identity(selected)):
        raise ValueError('session archive format or signed release differs')
    case = selected['public_reference_case']
    if (gate.canonical(archive['public_case']) != gate.canonical(case)
            or archive['answer'] != case['completed_response']):
        raise ValueError('different selected public reference request or completed answer')
    if not isinstance(archive['relay'], str):
        raise ValueError('invalid recorded relay')
    offer.endpoint(archive['relay'])
    octets(archive['capture_verifier_sha256'], 32, 'capture verifier digest')
    phases = archive['phases']
    if type(phases) is not list or len(phases) != len(observer.PHASE_NAMES):
        raise ValueError('incomplete observed frame sequence')
    previous = second(archive['started_at'])
    lengths = []
    for row, label in zip(phases, observer.PHASE_NAMES, strict=True):
        if (type(row) is not dict or set(row) != {'name', 'length', 'at'} or row['name'] != label
                or second(row['at']) < previous):
            raise ValueError('different frame order or observation clock moved backwards')
        previous = row['at']
        lengths.append(row['length'])
    if not phases[0]['at'] <= second(archive['offer_ready_at']) <= phases[1]['at']:
        raise ValueError('offer availability falls outside the observed forwarding interval')
    if second(archive['finished_at']) < previous:
        raise ValueError('client finish precedes the observed receipt')
    check_lengths(lengths, len(case['prompt'].encode()), len(case['completed_response'].encode()))
    if lengths[1] > offer.OFFER_LIMIT:
        raise ValueError('offer exceeds the selected service NSM limit')
    challenge = octets(archive['challenge'], lengths[0], 'client challenge')
    payload = octets(archive['offer'], lengths[1], 'public offer')
    response = octets(archive['response_ciphertext'], lengths[5], 'response ciphertext')
    receipt = octets(archive['receipt'], lengths[6], 'delivery receipt')
    if archive['format'] == FORMAT:
        for field, length in zip(observer.PAYLOAD_FIELDS[2:5], lengths[2:5], strict=True):
            octets(archive[field], length, field)
    if hashlib.sha256(response).digest() != receipt:
        raise ValueError('receipt differs from the digest of the observed response ciphertext')
    return archive, challenge, payload


def measured_offer(selected, challenge, payload):
    """Relate the approved ZTO1 offer to bytes read by --verify-eif-bootstrap."""
    measured = selected['eif_byte_measurements']
    kernel = measured['bootstrap_components']['kernel']
    files = measured['customer_ramdisk_files']
    pcrs = measured['measurements']
    if (files['rootfs/service'] != selected['service'] or files['rootfs/model.bf16'] != selected['model']
            or pcrs != selected['pcrs']):
        raise ValueError('session inputs differ from the measured release')
    # Match config::CHANNEL and the production preimage::{configuration,deployment,binding} encodings.
    suite = b'Noise_NK_25519_ChaChaPoly_SHA256'
    limits = (16_392).to_bytes(4, 'big') + (61_440).to_bytes(4, 'big')
    config = hashlib.sha256(b'confined-tee/config/v1\0one-request\0no-resume\0no-early-data\0' + suite + limits).digest()
    fields = b''.join(bytes.fromhex(h) for h in (selected['service']['sha256'], selected['model']['sha256'],
                                                 selected['tokenizer_sha256'])) + config
    document = payload[176:]
    if (payload[:4] != b'ZTO1' or payload[36:164] != fields or payload[164:172] != limits
            or not document or len(document) != int.from_bytes(payload[172:176], 'big')):
        raise ValueError('approved offer does not identify the measured release and channel')
    deployment = hashlib.sha256(b'zdr-tee/deployment-identity/v1\0' + fields).digest()
    key = payload[4:36]
    measurement = hashlib.sha256(b'confined-nitro/pcr012/v1\0' +
                                 b''.join(bytes.fromhex(pcrs[f'PCR{i}']) for i in range(3))).hexdigest()
    return {'eif': selected['eif'], 'kernel': kernel, 'pcrs': pcrs, 'service': selected['service'],
            'model': selected['model'], 'tokenizer_sha256': selected['tokenizer_sha256'],
            'configuration_sha256': config.hex(), 'deployment_sha256': deployment.hex(),
            'approved_measurement': measurement, 'document_sha256': offer.sha(document),
            'approved_report_data': offer.sha(b'confined-tee/attested-channel/v1\0' + suite + challenge + key + deployment)}


def check_offer(binary, policy, selected, data, *, verify_clock_window=False):
    archive, challenge, payload = checked_archive(data, selected)
    checked = offer.verify_public_offer(binary, policy, selected['client_policy_sha256'],
                                        challenge, archive['phases'][1]['at'], payload)
    low, high = archive['offer_ready_at'], archive['phases'][2]['at']
    result = {'release': archive['release'], 'public_case': archive['public_case'], 'approved_offer': checked,
              'client_clock_window': {'earliest_unix_second': low, 'latest_unix_second': high},
              'receipt_matches_response_ciphertext': True, 'capture_verifier_sha256': archive['capture_verifier_sha256'],
              'archive_sha256': offer.sha(data)}
    if 'bootstrap_components' in selected.get('eif_byte_measurements', {}):
        result['measured_offer'] = measured_offer(selected, challenge, payload)
    # The live collector forwarded each observed four-byte header unchanged.
    # Its checked big-endian length uniquely recovers those four bytes.
    result['wire_frames'] = None
    if archive['format'] == FORMAT:
        result['wire_frames'] = [
            {'phase': phase['name'], 'direction': direction, 'forwarded_at_unix_second': phase['at'],
             'wire_hex': phase['length'].to_bytes(4, 'big').hex() + archive[field]}
            for phase, direction, field in zip(archive['phases'], DIRECTIONS, observer.PAYLOAD_FIELDS, strict=True)
        ]
    if verify_clock_window:
        # The same Nitro timestamp can be at most 30 seconds ahead and 300 seconds
        # behind. No document can pass at both ends of a wider interval.
        if high - low > 330:
            raise ValueError('clock window exceeds the Nitro freshness interval')
        for sample in range(low, high + 1):
            if sample != archive['phases'][1]['at']:
                offer.verify_public_offer(binary, policy, selected['client_policy_sha256'], challenge, sample, payload)
        result['offer_verified_at_every_clock_window_second'] = True
    return result


def capture(directory, selected, trusted_client, verifier, relay, path, timeout, expected_verifier_sha256=None):
    if not path.parent.is_dir() or os.path.lexists(path):
        raise ValueError('capture requires a new archive path in an existing directory')
    case = selected['public_reference_case']
    with offer.verifier_snapshot(directory, selected, verifier, expected_verifier_sha256) as (binary, policy, verifier_sha):
        with tempfile.TemporaryDirectory(prefix='zdr-session-client-') as tmp:
            client = Path(tmp) / 'nitro-client'
            release.copy_trusted_client(trusted_client, client, selected)
            observation = observer.observe(client, policy, case, relay, timeout)
        archive = dict(format=FORMAT, release=identity(selected), public_case=case, relay=relay,
                       capture_verifier_sha256=verifier_sha, **observation)
        for key in observer.PAYLOAD_FIELDS:
            archive[key] = archive[key].hex()
        data = gate.canonical(archive)
        if len(data) > ARCHIVE_LIMIT:
            raise ValueError('session archive exceeds its public size limit')
        result = check_offer(binary, policy, selected, data)
    offer.publish_new(path, data)
    return result | {'capture_verifier_pin_checked': expected_verifier_sha256 is not None,
                     'scope': 'One completed reference request observed on the trusted client host.'}


def replay(directory, selected, verifier, path, expected_sha, expected_verifier_sha256=None, *, verify_clock_window=False):
    data = offer.read_bounded(path, ARCHIVE_LIMIT)
    if offer.sha(data) != expected_sha:
        raise ValueError('session archive differs from the independently retained digest')
    with offer.verifier_snapshot(directory, selected, verifier, expected_verifier_sha256) as (binary, policy, verifier_sha):
        result = check_offer(binary, policy, selected, data, verify_clock_window=verify_clock_window)
    return result | {'replay_verifier_sha256': verifier_sha, 'replay_verifier_pin_checked': expected_verifier_sha256 is not None,
                     'scope': 'Offer and ciphertext receipt reverified against the trusted record of the observed client run.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='mode', required=True)
    for mode in ('capture', 'replay'):
        cmd = modes.add_parser(mode)
        cmd.add_argument('--directory', type=Path, required=True)
        cmd.add_argument('--verification-key', type=Path, required=True)
        cmd.add_argument('--service-profile', choices=('original', 'framed'), required=True)
        cmd.add_argument('--trusted-client', type=Path, required=True)
        cmd.add_argument('--offer-verifier', type=Path, required=True)
        cmd.add_argument('--expected-verifier-sha256')
        cmd.add_argument('--archive', type=Path, required=True)
        cmd.add_argument('--verify-eif-bootstrap', action='store_true',
                         help='bind the approved offer to the measured kernel, service, model and PCRs')
        if mode == 'capture':
            cmd.add_argument('--relay', required=True, metavar='HOST:PORT')
            cmd.add_argument('--timeout', type=float, default=3600)
        else:
            cmd.add_argument('--verify-client-clock-window', action='store_true',
                             help="reverify this exact offer at every whole second bracketing the client's clock read")
            cmd.add_argument('--expected-sha256', required=True, help='archive digest from a trusted independent record')
    args = parser.parse_args()
    try:
        selected = release.validate(args.directory, args.verification_key, args.trusted_client,
                                    args.service_profile, verify_eif_payloads=True, verify_eif_bootstrap=args.verify_eif_bootstrap)
        if args.mode == 'capture':
            result = capture(args.directory, selected, args.trusted_client, args.offer_verifier, args.relay,
                             args.archive, args.timeout, args.expected_verifier_sha256)
        else:
            result = replay(args.directory, selected, args.offer_verifier, args.archive,
                            args.expected_sha256, args.expected_verifier_sha256,
                            verify_clock_window=args.verify_client_clock_window)
    except (OSError, ValueError, TypeError, KeyError) as error:
        parser.exit(1, str(error)+'\n')
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
