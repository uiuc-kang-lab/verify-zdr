#!/usr/bin/env python3
"""Join two genuine test-authority approvals to the measured reference release projections."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tee/release'))
import gate
import packaged_policy
import qualify_client_session as session

ARCHIVE = ROOT / 'assurance/evidence/reference-release-profiles.json'
PROFILES = ('original', 'framed')
FIELDS = ('service', 'client', 'model', 'tokenizer_sha256', 'eif', 'boot_components', 'pcrs')
TEST = 'tests::reference_releases::generated_report_for_each_measured_reference_release'

# Direct sources for this qualification and its production approval/measurement boundary.
# The upstream qualification may be regenerated with a new development signer.
INPUTS = (
    'proof/measured-reference-offers/check.py',
    'tee/Cargo.lock',
    'tee/nitro/Cargo.toml',
    'tee/nitro/aws-root.der',
    'tee/nitro/examples/verify-public-offer/main.rs',
    'tee/nitro/examples/verify-public-offer/tests.rs',
    'tee/nitro/examples/verify-public-offer/tests/reference_releases.rs',
    'tee/nitro/examples/verify-public-offer/approval.rs',
    'tee/nitro/src/config.rs',
    'tee/nitro/src/verify.rs',
    'tee/boundary/src/attestation_acceptance.rs',
    'tee/boundary/src/attestation_der.rs',
    'tee/boundary/src/attestation_document.rs',
    'tee/boundary/src/attestation_parser.rs',
    'tee/boundary/src/attestation_path.rs',
    'tee/boundary/src/client.rs',
    'tee/boundary/src/handshake.rs',
    'tee/boundary/src/nitro_client.rs',
    'tee/boundary/src/noise_nk.rs',
    'tee/boundary/src/offer.rs',
    'tee/boundary/src/p384_signature.rs',
    'tee/boundary/src/policy.rs',
    'tee/boundary/src/preimage.rs',
    'tee/src/channel.rs',
    'tee/src/noise.rs',
    'tee/src/policy.rs',
    'tee/release/gate.py',
    'tee/release/packaged_policy.py',
    'tee/release/qualify_client_session.py',
    'tee/release/qualify_offer.py',
)


def inputs_sha256():
    return {path: hashlib.sha256((ROOT / path).read_bytes()).hexdigest() for path in INPUTS}


def require(test, message):
    if not test:
        raise ValueError(message)


def qualification(path):
    record = json.loads(path.read_bytes())
    record = record.get('qualification', record)
    require(record['schema'] == 'reference-release-exercise-v1' and
            all(record[name] is False for name in
                ('live_attestation_checked', 'production_release', 'whole_application_proved')),
            'expected the full-size development reference exercise')
    return record['profiles']


def projection(profile):
    # These are the fields retained by exercise_reference_releases.qualify after it
    # matches the customer members to their signed sidecars and verifies all PCRs.
    return {**profile, 'eif_byte_measurements': {
        'bootstrap_components': profile['boot_components'], 'measurements': profile['pcrs'],
        'customer_ramdisk_files': {'rootfs/service': profile['service'], 'rootfs/model.bf16': profile['model']}}}


def joined(name, profiles, out):
    profile = profiles[name]
    facts = json.loads((out / (name + '.json')).read_bytes())
    wire = bytes.fromhex(facts['offer'])
    approval = facts['approval']
    digest = lambda data: hashlib.sha256(data).hexdigest()
    challenge = hashlib.sha256(('public test challenge: ' + profile['eif']['sha256']).encode()).digest()
    policy = facts['policy'].encode()
    require(approval['challenge'] == challenge.hex() and approval['responder_key'] == wire[4:36].hex()
            and approval['offer_sha256'] == digest(wire) and approval['policy_sha256'] == digest(policy),
            'approved input differs from exported input')
    manifest = dict(version=1, executable_sha256=profile['service']['sha256'],
                    model_sha256=profile['model']['sha256'], tokenizer_sha256=profile['tokenizer_sha256'],
                    model_bytes=profile['model']['bytes'])
    require(packaged_policy.matches(policy, manifest, profile['pcrs']), 'policy differs from normal package spelling')
    result = session.measured_offer(projection(profile), challenge, wire)
    source = [manifest[key] for key in ('executable_sha256', 'model_sha256', 'tokenizer_sha256')]
    require(facts['deployment_fields'] == source + [result['configuration_sha256']]
            and result['deployment_sha256'] == facts['deployment_sha256']
            and result['document_sha256'] == digest(wire[176:]), 'deployment or document identity differs')
    require(result['approved_report_data'] == facts['report_data']
            and result['approved_measurement'] == facts['measurement']
            and facts['pcrs'] == [profile['pcrs'][f'PCR{i}'] for i in range(3)], 'authenticated claims differ')
    require(facts['verified_signer_point'] == facts['authorized_signer_point']
            and len(bytes.fromhex(facts['verified_signer_point'])) == 97, 'unexpected ES384 signer')
    require(result['eif'] == profile['eif'] and result['kernel'] == profile['boot_components']['kernel']
            and result['pcrs'] == profile['pcrs'] and result['service'] == profile['service']
            and result['model'] == profile['model'] and result['tokenizer_sha256'] == profile['tokenizer_sha256'],
            'measured source fields differ')
    other = profiles['framed' if name == 'original' else 'original']
    try:
        session.measured_offer(projection(other), challenge, wire)
    except ValueError as error:
        require(str(error) == 'approved offer does not identify the measured release and channel',
                'unexpected rejection of opposite profile')
    else:
        raise ValueError('opposite measured profile accepted')
    return {**{key: result[key] for key in ('eif', 'service', 'model', 'kernel', 'pcrs', 'tokenizer_sha256',
                                              'configuration_sha256', 'deployment_sha256', 'approved_measurement',
                                              'approved_report_data')},
            'trusted_client': profile['client'], 'challenge': challenge.hex(), 'responder': approval['responder_key'],
            'policy_sha256': digest(policy)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--qualification', type=Path, default=ARCHIVE,
                        help='archived wrapper or the original full-size exercise JSON')
    for field in ('original-service', 'framed-service', 'trusted-client', 'model'):
        parser.add_argument('--' + field, type=Path, required=True)
    parser.add_argument('--check', action='store_true', help='also compare the stable result to evidence.json')
    args = parser.parse_args()
    inputs = inputs_sha256()
    profiles = qualification(args.qualification)
    archived = qualification(ARCHIVE)
    for name in PROFILES:
        require(all(profiles[name][k] == archived[name][k] for k in FIELDS), 'different reference profile ' + name)
    # Independently stream the supplied bytes. No model or ELF is copied or executed.
    common = {'model': gate.record(args.model), 'client': gate.record(args.trusted_client),
              'tokenizer_sha256': gate.tokenizer_digest()}
    for name in PROFILES:
        require(gate.record(getattr(args, name + '_service')) == profiles[name]['service']
                and all(profiles[name][key] == value for key, value in common.items()),
                'supplied artifacts differ from measured ' + name)
    with tempfile.TemporaryDirectory() as temp:
        out = Path(temp)
        env = dict(os.environ, ZDR_REFERENCE_QUALIFICATION=str(args.qualification.resolve()),
                   ZDR_REFERENCE_OFFER_OUTPUT=str(out))
        subprocess.run(['cargo', 'test', '--locked', '--offline', '--manifest-path', 'tee/Cargo.toml',
                        '-p', 'confined-nitro', '--no-default-features', '--features', 'client',
                        '--example', 'verify-public-offer', TEST, '--', '--exact'],
                       check=True, cwd=ROOT, env=env, stdout=sys.stderr)
        result = {'schema': 'local-es384-reference-offers-v1', 'inputs_sha256': inputs,
                  'scope': {'local_ephemeral_authority': True, 'live_attestation_checked': False,
                            'operator_authorization_checked': False, 'native_arm_execution': False},
                  'rejections_per_profile': ['embedded AWS root', 'different challenge', 'opposite policy',
                                             'opposite PCRs only', 'opposite service only', 'opposite measured release'],
                  'profiles': {name: joined(name, profiles, out) for name in PROFILES}}
    require(inputs_sha256() == inputs, 'qualification source changed during the replay')
    if args.check:
        require(json.loads((HERE / 'evidence.json').read_bytes()) == result, 'reference result changed')
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
