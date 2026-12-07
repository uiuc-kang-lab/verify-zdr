import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import validate_padded_package as padded
from validate_padded_package import gate


class PaddedSelection(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.directory = Path(scratch.name)
        inputs = padded.reference(padded.INPUTS)
        image = padded.reference(padded.IMAGE)
        policy = gate.ROOT / 'proof/padded-arm64-eif/client-policy.json'
        (self.directory / policy.name).write_bytes(policy.read_bytes())
        # Use the signed packager's supported measurement format with the
        # archived development PCR values. The archive records a different CLI spelling.
        description = dict(image['nitro_cli']['description'])
        description['Measurements'] = {
            'HashAlgorithm': 'Sha384', **image['checked_payload_and_bootstrap']['measurements']}
        measurements = self.directory / 'measurements.json'
        measurements.write_text(json.dumps({'Measurements': description['Measurements']}))
        self.release = {
            'build': {'inputs': {'target': inputs['target']}},
            'trusted_client': inputs['artifacts']['nitro-client'],
            'artifacts': {**image['payload_artifacts'], 'client-policy.json': gate.record(policy),
                          'service.eif': image['file'], 'measurements.json': gate.record(measurements)},
            'eif_inspection': {'eif': dict(image['file']), 'description': description},
        }
        self.pin = gate.fingerprint(self.release)
        self.policy_pin = gate.digest(policy)

    def test_archived_components_and_pcrs_in_release_format(self):
        _, image, pcrs = padded.select(self.directory, self.release, self.pin, self.policy_pin)
        self.assertEqual(pcrs, image['checked_payload_and_bootstrap']['measurements'])

    def test_independent_selections(self):
        for receipt, policy in [('0' * 64, self.policy_pin), (self.pin, '0' * 64)]:
            with self.subTest(receipt=receipt, policy=policy), self.assertRaises(ValueError):
                padded.select(self.directory, self.release, receipt, policy)

    def test_other_client_payload_and_inspection(self):
        for path in [('trusted_client', 'sha256'), ('artifacts', 'image/service', 'sha256'),
                     ('artifacts', 'image/deployment.json', 'sha256'), ('eif_inspection', 'eif', 'sha256')]:
            release = copy.deepcopy(self.release)
            parent = release
            for part in path[:-1]:
                parent = parent[part]
            parent[path[-1]] = '0' * 64
            with self.subTest(path=path), self.assertRaises(ValueError):
                padded.select(self.directory, release, gate.fingerprint(release), self.policy_pin)

    def test_changed_policy_snapshot(self):
        policy = self.directory / 'client-policy.json'
        policy.write_bytes(policy.read_bytes().replace(b'"pcr0"', b'"pcr2"'))
        with self.assertRaises(ValueError):
            padded.select(self.directory, self.release, self.pin, self.policy_pin)

    def test_signed_nonstandard_policy_encoding(self):
        policy = self.directory / 'client-policy.json'
        policy.write_bytes(policy.read_bytes() + b' ')
        self.release['artifacts']['client-policy.json'] = gate.record(policy)
        with self.assertRaisesRegex(ValueError, 'policy bytes'):
            padded.select(self.directory, self.release, gate.fingerprint(self.release), gate.digest(policy))

    def test_offline_join_uses_signed_file_and_component_checks(self):
        verified = padded.reference(padded.IMAGE)['checked_payload_and_bootstrap']
        args = (self.directory, Path('release-key.pem'), Path('client'), 'signer', self.pin, self.policy_pin)
        with patch.object(padded.release_gate, 'pinned_release', return_value=(self.release, 'signer')) as signed:
            with patch.object(padded.eif_measurements, 'verify', return_value=verified) as image:
                result = padded.validate(*args)
                signed.assert_called_once_with(*args[:4])
                image.assert_called_once_with(
                    self.directory / 'service.eif', self.release['artifacts']['service.eif'],
                    verified['measurements'], False, payload_artifacts=self.release['artifacts'],
                    bootstrap_profile=verified['bootstrap_components'])
                self.assertEqual(result['measured_image'], verified)
                self.assertFalse(result['live_attestation_checked'])
                self.assertFalse(result['whole_application_proved'])
            wrong = copy.deepcopy(verified)
            wrong['customer_ramdisk_files']['env']['bytes'] += 1
            with patch.object(padded.eif_measurements, 'verify', return_value=wrong), self.assertRaisesRegex(
                    ValueError, 'environment'):
                padded.validate(*args)

    def test_unsigned_development_receipt_cannot_enter_package_validation(self):
        with self.assertRaises((ValueError, OSError)):
            padded.validate(self.directory, self.directory / 'missing-key.pem', self.directory / 'nitro-client',
                            '0' * 64, self.pin, self.policy_pin)
