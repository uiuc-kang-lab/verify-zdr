#!/usr/bin/env python3
"""Acquire a signed observer record or verify that same record at its historical clock window."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import gate
from exercise_reference_releases import canonical as map_bytes, proof_fields
import qualify_observer_tcp_returns as tcp
import qualify_offer as offer
import validate_application_release as release

FORMAT = 'fv-zdr-witnessed-completed-tcp-session-v2'
V1_FORMAT = 'fv-zdr-witnessed-completed-tcp-session-v1'
LIMIT = tcp.LIMIT + 16_384
# Released original v1 collector. Its signature still commits to this exact source.
ORIGINAL_COLLECTOR = 'b4cdca44682e6e22c8d0b71e8e875621e7f0e0dc6bd2fc7ac49137bdf6d49cea'
FIRST_V2_COLLECTOR = '17026591477a8e0219d3b570bccf298f591bf46da69e90e43b91ced87739c732'
V1_COLLECTORS = {ORIGINAL_COLLECTOR, '7af16e7d547f383cd581b48c13b533460bcc8c21087b1f68a42dc257647009d3'}


def public_der(path, *, private=False):
    cmd = ['openssl', 'pkey']
    if not private:
        cmd.append('-pubin')
    cmd.extend(['-in', str(path), '-pubout', '-outform', 'DER'])
    result = subprocess.run(cmd, stdin=subprocess.DEVNULL, capture_output=True)
    if result.returncode:
        raise ValueError('cannot read the selected key for this observer workflow')
    return result.stdout


def der_item(data, tag):
    """Read a length-delimited field from public DER already emitted by OpenSSL."""
    if len(data) < 2 or data[0] != tag:
        raise ValueError('cannot qualify public key DER')
    size, start = data[1], 2
    if size >= 128:
        width = size - 128
        if not 1 <= width <= 4 or len(data) < start + width:
            raise ValueError('cannot qualify public key DER length')
        size = int.from_bytes(data[start:start + width], 'big')
        start += width
    end = start + size
    if end > len(data):
        raise ValueError('cannot qualify truncated public key DER')
    return data[start:end], data[end:]


def public_algorithm(spki):
    sequence, trailing = der_item(spki, 0x30)
    if trailing:
        raise ValueError('cannot qualify trailing data in public key DER')
    algorithm, subject_key = der_item(sequence, 0x30)
    oid, parameters = der_item(algorithm, 0x06)
    return oid.hex(), parameters, subject_key


def signing_identity(spki):
    """Compare signing components, preserving the original SPKI as the archival pin."""
    oid, _, _ = public_algorithm(spki)
    if oid in ('2a864886f70d010101', '2a864886f70d01010a'):  # rsaEncryption or RSASSA-PSS
        scheme, command = 'RSA', ['rsa', '-RSAPublicKey_out']  # DER modulus and public exponent
    elif oid == '2a8648ce380401':  # id-dsa
        scheme, command = 'DSA', ['dsa', '-pubout']  # DER domain parameters and public value
    elif oid == '2a8648ce3d0201':  # id-ecPublicKey
        scheme, command = 'EC', ['ec', '-pubout', '-param_enc', 'named_curve', '-conv_form', 'uncompressed']
    else:
        raise ValueError('cannot qualify distinct signing components for this public key')
    result = subprocess.run(['openssl', *command, '-pubin', '-inform', 'DER', '-outform', 'DER'],
                            input=spki, capture_output=True)
    if result.returncode or not result.stdout:
        raise ValueError('cannot qualify distinct signing components for this public key')
    if scheme == 'DSA':
        algorithm, parameters, _ = public_algorithm(result.stdout)
        domain, rest = der_item(parameters, 0x30)
        for _ in range(3):  # p, q and g
            _, domain = der_item(domain, 0x02)
        if algorithm != oid or domain or rest:
            raise ValueError('cannot qualify DSA domain parameters')
    if scheme == 'EC':
        algorithm, parameters, public = public_algorithm(result.stdout)
        _, after_group = der_item(parameters, 0x06)
        point, after_point = der_item(public, 0x03)
        if algorithm != oid or after_group or after_point or not point.startswith(b'\x00\x04'):
            raise ValueError('cannot qualify a named group and uncompressed EC point')
    return scheme, result.stdout


def snapshot_public(source, target):
    target.write_bytes(offer.read_bounded(source, 65_536))
    spki = public_der(target)
    return offer.sha(spki), signing_identity(spki)


def qualification_binding(report):
    """Commit to the actual completed validator report and its two reference-archive maps."""
    proofs = dict(proof_fields(report))
    evidence = report['evidence_sha256']
    if not proofs or not evidence:
        raise ValueError('signed release qualification lacks its proof fields or evidence paths')
    return {'service_profile': report['service_profile'], 'qualification_sha256': gate.fingerprint(report),
            'proof_map_sha256': offer.sha(map_bytes(proofs)), 'proof_map_count': len(proofs),
            'evidence_map_sha256': offer.sha(map_bytes(evidence)), 'evidence_map_count': len(evidence)}


def statement(data, release_key, observer_key, release_digest, collector, selection=None):
    result = {'purpose': V1_FORMAT if selection is None else FORMAT, 'socket_archive_sha256': offer.sha(data),
            'signed_release_sha256': release_digest, 'release_signer_spki_der_sha256': release_key,
            'observer_spki_der_sha256': observer_key,
            'witness_collector_sha256': collector}
    if selection is not None:
        result['proof_selection'] = selection
    return result


def unpack(path, digest, out):
    raw = offer.read_bounded(path, LIMIT)
    if offer.sha(raw) != digest:
        raise ValueError('witness differs from independently retained digest')
    envelope = json.loads(raw)
    if (type(envelope) is not dict or set(envelope) != {'archive', 'statement', 'signature_hex'}
            or gate.canonical(envelope) != raw):
        raise ValueError('invalid witnessed-session envelope')
    capture = gate.canonical(envelope['archive'])
    if len(capture) > tcp.LIMIT:
        raise ValueError('enclosed TCP archive exceeds its size limit')
    encoded = envelope['signature_hex']
    if (type(encoded) is not str or not 0 < len(encoded) <= 8192
            or len(encoded) % 2 or not re.fullmatch('[0-9a-f]+', encoded)):
        raise ValueError('invalid witness signature encoding')
    out.write_bytes(capture)
    return capture, envelope['statement'], bytes.fromhex(encoded)


def qualify(args):
    fresh = args.mode == 'capture'
    if fresh and (not args.archive.parent.is_dir() or os.path.lexists(args.archive)):
        raise ValueError('capture requires a new witness path in an existing directory')
    with tempfile.TemporaryDirectory(prefix='zdr-witnessed-session-') as tmp:
        work = Path(tmp)
        operator = work / 'release.pub'
        observer = work / 'observer.pub'
        op_id, op_signer = snapshot_public(args.verification_key, operator)
        expected_signer = getattr(args, 'expected_release_signer_spki_sha256', None)
        if expected_signer is not None:
            release.check_release_signer_pin(op_id, expected_signer)
        obs_id, obs_signer = snapshot_public(args.observer_key, observer)
        if op_signer == obs_signer:
            raise ValueError('independent witness mode requires distinct release and observer keys')
        inner = work / 'tcp.json'
        msg = work / 'statement.json'
        sig = Path(str(msg) + '.sig')
        collector = gate.digest(Path(__file__))
        selection_bound = True
        pin = getattr(args, 'expected_qualification_sha256', None)
        if fresh:
            if signing_identity(public_der(args.observer_signing_key, private=True)) != obs_signer:
                raise ValueError('observer signing key differs from the pinned observer key')
        else:
            data, endorsed, signature = unpack(args.archive, args.expected_sha256, inner)
            if type(endorsed) is not dict:
                raise ValueError('witness does not identify a reviewed collector')
            origin = endorsed.get('witness_collector_sha256')
            selection_bound = endorsed.get('purpose') == FORMAT and origin in (collector, FIRST_V2_COLLECTOR)
            legacy = (endorsed.get('purpose') == V1_FORMAT and isinstance(origin, str)
                      and origin in V1_COLLECTORS)
            if not (legacy or selection_bound):
                raise ValueError('witness does not identify a reviewed collector for this format')
            if selection_bound and type(endorsed.get('proof_selection')) is not dict:
                raise ValueError('witness lacks a signed proof selection')
            expected = statement(data, op_id, obs_id, args.expected_release_sha256, origin,
                                 endorsed.get('proof_selection') if selection_bound else None)
            if gate.canonical(endorsed) != gate.canonical(expected):
                raise ValueError('witness does not identify this archive, release, collector and selected keys')
            msg.write_bytes(gate.canonical(expected))
            sig.write_bytes(signature)
            gate.verify_signature(msg, observer)

        selected = release.validate(args.directory, operator, args.trusted_client, args.service_profile,
                                    verify_eif_payloads=True, verify_eif_bootstrap=True)
        if selected['signed_release_sha256'] != args.expected_release_sha256:
            raise ValueError('signed release differs from the independently selected release digest')
        if selection_bound:
            selection = qualification_binding(selected)
            if not fresh and gate.canonical(expected['proof_selection']) != gate.canonical(selection):
                raise ValueError('signed proof selection differs from the current release qualification')
            if pin is not None and pin != selection['qualification_sha256']:
                raise ValueError('release qualification differs from the independently selected qualification digest')
        elif pin is not None:
            raise ValueError('historical v1 witness did not sign a proof selection')
        if fresh:
            tcp.capture(args.directory, selected, args.trusted_client, args.offer_verifier,
                        args.expected_verifier_sha256, args.relay, inner, args.timeout)
            data = offer.read_bounded(inner, tcp.LIMIT)
            expected = statement(data, op_id, obs_id, args.expected_release_sha256, collector, selection)

        checked = tcp.replay(args.directory, selected, args.offer_verifier, args.expected_verifier_sha256,
                             inner, expected['socket_archive_sha256'], check_clock=True)
        if fresh:
            gate.write_receipt(msg, expected, args.observer_signing_key, observer)
            signature = offer.read_bounded(sig, 4096)
            envelope = gate.canonical({'archive': json.loads(data), 'statement': expected,
                                       'signature_hex': signature.hex()})
            if len(envelope) > LIMIT:
                raise ValueError('completed witness exceeds its size limit')
            offer.publish_new(args.archive, envelope)
            digest = offer.sha(envelope)
        else:
            digest = args.expected_sha256
    if expected_signer is not None:
        checked['release_signer_spki_der_sha256'] = op_id
    return {**checked, 'observer_endorsement': expected, 'witness_sha256': digest,
            'distinct_public_signing_components_checked': True, 'capture_proof_selection_bound': selection_bound,
            'operation': 'captured' if fresh else 'historical_replay'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='mode', required=True)
    for name in ('capture', 'replay'):
        cmd = modes.add_parser(name)
        for arg in ('directory', 'verification-key', 'observer-key', 'trusted-client', 'offer-verifier', 'archive'):
            cmd.add_argument('--' + arg, type=Path, required=True)
        cmd.add_argument('--service-profile', choices=('original', 'framed'), required=True)
        cmd.add_argument('--expected-verifier-sha256', required=True)
        cmd.add_argument('--expected-release-signer-spki-sha256',
                         help='independently authorized SHA-256 of the release public key in DER SPKI form')
        cmd.add_argument('--expected-qualification-sha256',
                         help='require this independently selected canonical qualification digest and a v2 witness')
        cmd.add_argument('--expected-release-sha256', required=True, help='independently selected signed receipt content SHA-256')
        if name == 'capture':
            cmd.add_argument('--observer-signing-key', type=Path, required=True)
            cmd.add_argument('--relay', required=True)
            cmd.add_argument('--timeout', type=float, default=3600)
        else:
            cmd.add_argument('--expected-sha256', required=True, help='independently retained whole witness SHA-256')
    args = parser.parse_args()
    try:
        print(json.dumps(qualify(args), indent=2, sort_keys=True))
    except (OSError, KeyError, TypeError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, str(error) + '\n')


if __name__ == '__main__':
    main()
