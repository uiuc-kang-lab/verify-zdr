#!/usr/bin/env python3
"""Bind an independently selected signed package to the padded ARM64 proof inputs."""
import argparse
import hashlib
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tee/release"))

import eif_measurements
import gate
import packaged_policy
import validate_application_release as release_gate

INPUTS = 'tee/release/padded-inputs-evidence.json'
IMAGE = 'proof/padded-arm64-eif/evidence.json'
PINS = {
    INPUTS: '920508fe8b8760cce5d1ea5449d8bb861f6aabf886f9de1ba7eb7a3b991c4a45',
    IMAGE: '4f8c2613fc97d34a65ddf6206a4a48750000111ba3827fe486e0dd8b70bd91b7',
}


def reference(name):
    raw = (gate.ROOT / name).read_bytes()
    if hashlib.sha256(raw).hexdigest() != PINS[name]:
        raise ValueError(f'changed padded proof reference: {name}')
    return json.loads(raw)


def select(directory, release, receipt_pin, policy_pin):
    if gate.fingerprint(release) != receipt_pin:
        raise ValueError('signed receipt differs from the independent release selection')
    artifacts = release['artifacts']
    inputs = reference(INPUTS)
    image = reference(IMAGE)
    if (release['trusted_client'] != inputs['artifacts']['nitro-client']
            or release['build']['inputs']['target'] != inputs['target']
            or any(artifacts[name] != record for name, record in image['payload_artifacts'].items())):
        raise ValueError('signed client, target or measured payload differs from the padded proof inputs')
    if artifacts['client-policy.json']['sha256'] != policy_pin:
        raise ValueError('signed policy differs from the independent policy selection')
    _, raw = release_gate.signed_json_snapshot(directory, artifacts, 'client-policy.json')
    desc = release['eif_inspection']['description']
    pcrs = gate.checked_eif_description(desc)
    if not packaged_policy.matches(raw, inputs['manifest'], pcrs):
        raise ValueError('signed policy bytes differ from the padded manifest and measured PCRs')
    inspection = release['eif_inspection']
    measured = release_gate.signed_json(directory, artifacts, 'measurements.json')
    if inspection['eif'] != artifacts['service.eif'] or gate.checked_measurements(measured['Measurements']) != pcrs:
        raise ValueError('signed measurements or inspection select a different EIF')
    return inputs, image, pcrs


def validate(directory, key, client, signer_pin, receipt_pin, policy_pin):
    release, signer = release_gate.pinned_release(directory, key, client, signer_pin)
    inputs, image, pcrs = select(directory, release, receipt_pin, policy_pin)
    artifacts = release['artifacts']
    desc = release['eif_inspection']['description']
    expected = image['checked_payload_and_bootstrap']
    measured = eif_measurements.verify(
        directory / 'service.eif', artifacts['service.eif'], pcrs, desc['IsSigned'],
        payload_artifacts=artifacts, bootstrap_profile=expected['bootstrap_components'])
    if measured['customer_ramdisk_files'] != expected['customer_ramdisk_files']:
        raise ValueError('measured customer files or environment differ from the padded reference')
    return {
        'scope': 'Offline signed package and measured component correspondence for padded-v1',
        'signed_release_sha256': receipt_pin, 'release_signer_spki_der_sha256': signer,
        'client_policy_sha256': policy_pin, 'trusted_client': release['trusted_client'],
        'eif': artifacts['service.eif'], 'eif_has_signature_section': desc['IsSigned'],
        'measured_image': measured, 'configuration_sha256': inputs['configuration_sha256'],
        'deployment_identity_sha256': inputs['deployment_identity_sha256'],
        'proof_references_sha256': PINS, 'live_attestation_checked': False, 'whole_application_proved': False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('directory', 'verification-key', 'trusted-client'):
        parser.add_argument('--' + name, required=True, type=Path)
    for name in ('release-signer-spki', 'signed-release', 'policy'):
        parser.add_argument('--expected-' + name + '-sha256', required=True)
    args = parser.parse_args()
    try:
        result = validate(args.directory, args.verification_key, args.trusted_client,
                          args.expected_release_signer_spki_sha256, args.expected_signed_release_sha256,
                          args.expected_policy_sha256)
    except (ValueError, OSError, TypeError, KeyError) as exc:
        parser.exit(1, str(exc) + '\n')
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
