"""Two signing roles and a real loopback collector, using inert public offer/traffic fixtures."""
import argparse
import copy
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import qualify_witnessed_session as witness
import test_observe_client_session as framing


class WitnessTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for name in ('operator', 'observer', 'other'):
            priv = self.root / (name + '.priv')
            pub = self.root / (name + '.pub')
            subprocess.run(['openssl', 'genpkey', '-algorithm', 'EC', '-pkeyopt',
                            'ec_paramgen_curve:P-256', '-out', str(priv)], check=True, capture_output=True)
            subprocess.run(['openssl', 'pkey', '-in', str(priv), '-pubout', '-out', str(pub)],
                           check=True, capture_output=True)
        client = self.root / 'client'
        client.write_text(f'#!{sys.executable}\n' + framing.CLIENT)
        client.chmod(0o700)
        helper = self.root / 'offer-helper'
        helper.write_text('test approval only')
        policy = self.root / 'client-policy.json'
        policy.write_text('ordinary')
        self.message = {'client_policy_sha256': witness.gate.digest(policy),
                        'trusted_client': witness.gate.record(client),
                        'public_reference_case': dict(witness.tcp.ordinary.PUBLIC_CASE)}
        self.receipt = self.root / 'release-receipt.json'
        self.sign_release('operator')
        self.cap = argparse.Namespace(expected_release_sha256=witness.gate.digest(self.receipt), mode='capture', directory=self.root,
                                      verification_key=self.root/'operator.pub',
                                      observer_key=self.root/'observer.pub', trusted_client=client,
                                      service_profile='original', offer_verifier=helper,
                                      expected_verifier_sha256=witness.gate.digest(helper),
                                      archive=self.root/'observed.json', timeout=7,
                                      observer_signing_key=self.root/'observer.priv')
        self.validation_keys = []
        # The package payload and its signing key stay fixed when a verifier's proof catalog changes.
        self.selection = {'application': {'proof_sha256': '4'*64, 'requires_trusted_clock': True},
                          'evidence_sha256': {'proof/example/evidence.json': '4'*64}}
        self.last_report = None

        def validate(directory, key, trusted, profile, *, verify_eif_payloads, verify_eif_bootstrap):
            self.assertEqual(directory, self.root)
            self.assertTrue(verify_eif_payloads and verify_eif_bootstrap)
            self.assertEqual(witness.gate.record(trusted), self.message['trusted_client'])
            self.validation_keys.append(witness.public_der(key))
            raw = witness.gate.verify_signature(self.receipt, key)
            self.last_report = json.loads(raw) | self.selection | {
                'service_profile': profile, 'signed_release_sha256': witness.offer.sha(raw)}
            return self.last_report

        self.enter_patch(witness.release, 'validate', side_effect=validate)
        self.verify = self.enter_patch(witness.offer, 'verify_public_offer', return_value={'fixture': True})

    def enter_patch(self, module, name, **kwargs):
        mock = patch.object(module, name, **kwargs)
        self.addCleanup(mock.stop)
        return mock.start()

    def sign_release(self, name):
        witness.gate.write_receipt(self.receipt, self.message, self.root/(name+'.priv'), self.root/(name+'.pub'))

    def acquire(self):
        with framing.relay_fixture() as (relay, _, errors):
            self.cap.relay = relay
            report = witness.qualify(self.cap)
        self.assertEqual(errors, [])
        self.assertEqual(report['operation'], 'captured')
        self.assertTrue(report['offer_verified_at_every_clock_window_second'])
        replay = copy.copy(self.cap)
        replay.mode = 'replay'
        replay.expected_sha256 = report['witness_sha256']
        return report, replay

    def test_completed_session_and_historical_replay(self):
        observed, replay = self.acquire()
        argv = ['qualify_witnessed_session', 'replay', '--directory', str(replay.directory),
                '--verification-key', str(replay.verification_key), '--observer-key', str(replay.observer_key),
                '--trusted-client', str(replay.trusted_client), '--offer-verifier', str(replay.offer_verifier),
                '--archive', str(replay.archive), '--service-profile', replay.service_profile,
                '--expected-verifier-sha256', replay.expected_verifier_sha256,
                '--expected-release-sha256', replay.expected_release_sha256, '--expected-sha256', replay.expected_sha256]
        with patch.object(witness.tcp, 'capture', side_effect=AssertionError('replay tried to acquire')), \
             patch.object(sys, 'argv', argv), patch('sys.stdout', new_callable=io.StringIO) as output:
            witness.main()
        checked = json.loads(output.getvalue())
        self.assertEqual(checked['operation'], 'historical_replay')
        self.assertIs(checked['distinct_public_signing_components_checked'], True)
        self.assertEqual(checked['observer_endorsement'], observed['observer_endorsement'])
        self.assertEqual(checked['wire_frames'], observed['wire_frames'])
        low = checked['client_clock_window']['earliest_unix_second']
        high = checked['client_clock_window']['latest_unix_second']
        inputs = {(call.args[2], call.args[3], call.args[4], call.args[5]) for call in self.verify.call_args_list}
        self.assertEqual(inputs, {(self.message['client_policy_sha256'], framing.CHALLENGE, t, framing.OFFER)
                                  for t in range(low, high + 1)})
        self.assertEqual(len(checked['wire_frames']), 7)
        self.assertTrue(checked['receipt_matches_response_ciphertext'])
        statement = checked['observer_endorsement']
        for name, field in [('operator', 'release_signer_spki_der_sha256'), ('observer', 'observer_spki_der_sha256')]:
            # Independent public identity and a different PEM representation of the same public key.
            pub = self.root / (name + '.pub')
            der = subprocess.check_output(['openssl', 'pkey', '-pubin', '-in', str(pub), '-outform', 'DER'])
            self.assertEqual(witness.offer.sha(der), statement[field])
            pub.write_bytes(b'\n' + pub.read_bytes())
        self.assertEqual(witness.qualify(replay)['observer_endorsement'], statement)
        self.assertEqual(len(set(self.validation_keys)), 1)

    def test_independent_release_spki_in_both_modes_and_earlier_v2(self):
        expected = witness.offer.sha(witness.public_der(self.cap.verification_key))
        wrong = witness.offer.sha(witness.public_der(self.root / 'other.pub'))
        self.cap.expected_release_signer_spki_sha256 = wrong
        with patch.object(witness.tcp, 'capture', side_effect=AssertionError('contacted a relay')):
            with self.assertRaisesRegex(ValueError, 'release signer differs'):
                witness.qualify(self.cap)
        self.assertFalse(self.cap.archive.exists())
        self.cap.expected_release_signer_spki_sha256 = expected
        captured, replay = self.acquire()
        self.assertEqual(captured['release_signer_spki_der_sha256'], expected)
        replay.expected_qualification_sha256 = captured['observer_endorsement']['proof_selection']['qualification_sha256']
        self.assertEqual(witness.qualify(replay)['release_signer_spki_der_sha256'], expected)
        replay.expected_release_signer_spki_sha256 = wrong
        with self.assertRaisesRegex(ValueError, 'release signer differs'):
            witness.qualify(replay)
        replay.expected_release_signer_spki_sha256 = expected
        old = json.loads(replay.archive.read_bytes())
        old['statement']['witness_collector_sha256'] = witness.FIRST_V2_COLLECTOR
        msg = self.root / 'earlier-v2-statement'
        witness.gate.write_receipt(msg, old['statement'], self.cap.observer_signing_key, replay.observer_key)
        old['signature_hex'] = Path(str(msg) + '.sig').read_bytes().hex()
        replay.archive.write_bytes(witness.gate.canonical(old))
        replay.expected_sha256 = witness.gate.digest(replay.archive)
        checked = witness.qualify(replay)
        self.assertTrue(checked['capture_proof_selection_bound'])
        self.assertEqual(checked['observer_endorsement']['proof_selection'], captured['observer_endorsement']['proof_selection'])
        self.assertEqual(checked['release_signer_spki_der_sha256'], expected)

    def test_encoded_observer_pin_matches_its_signing_key_and_remains_the_exact_pin(self):
        observer = self.root / 'observer.pub'
        public = witness.public_der(observer)
        normalized = witness.signing_identity(public)
        self.assertEqual(normalized[0], 'EC')
        # OpenSSL supports several public encodings of the same named-curve point.
        for parameters, point in [('named_curve', 'compressed'), ('explicit', 'uncompressed')]:
            converted = subprocess.check_output(['openssl', 'pkey', '-in', str(self.cap.observer_signing_key),
                                                 '-pubout', '-ec_param_enc', parameters, '-ec_conv_form', point])
            observer.write_bytes(converted)
            view = witness.public_der(observer)
            self.assertNotEqual(view, public)
            self.assertEqual(witness.signing_identity(view), normalized)
        report, replay = self.acquire()
        self.assertEqual(report['observer_endorsement']['observer_spki_der_sha256'], witness.offer.sha(view))
        self.assertEqual(witness.qualify(replay)['operation'], 'historical_replay')

    def test_role_check_uses_normalized_components_for_capture_and_replay(self):
        component = ('EC', b'normalized test point')
        for mode in ('capture', 'replay'):
            args = copy.copy(self.cap)
            args.mode = mode
            with self.subTest(mode=mode), patch.object(witness, 'snapshot_public',
                    side_effect=[('a'*64, component), ('b'*64, component)]), \
                 patch.object(witness.tcp, 'capture', side_effect=AssertionError('acquired')), \
                 patch.object(witness, 'unpack', side_effect=AssertionError('read archive')):
                with self.assertRaisesRegex(ValueError, 'distinct release and observer keys'):
                    witness.qualify(args)

    def test_dsa_identity_survives_a_public_key_round_trip(self):
        params = self.root / 'domain'
        key = self.root / 'dsa.key'
        pub = self.root / 'dsa.pub'
        for args in (['genpkey', '-genparam', '-algorithm', 'DSA', '-pkeyopt', 'dsa_paramgen_bits:2048',
                      '-out', str(params)], ['genpkey', '-paramfile', str(params), '-out', str(key)],
                     ['pkey', '-in', str(key), '-pubout', '-out', str(pub)]):
            subprocess.run(['openssl', *args], check=True, capture_output=True)
        original = witness.signing_identity(witness.public_der(key, private=True))
        self.assertEqual(original[0], 'DSA')
        self.assertEqual(witness.signing_identity(witness.public_der(pub)), original)

    def test_rsa_algorithm_parameters_leave_modulus_and_exponent_unchanged(self):
        private = self.root / 'pss.key'
        subprocess.run(['openssl', 'genpkey', '-algorithm', 'RSA-PSS', '-pkeyopt', 'rsa_keygen_bits:2048',
                        '-pkeyopt', 'rsa_pss_keygen_md:sha256', '-out', str(private)], check=True, capture_output=True)
        restricted = witness.public_der(private, private=True)
        scheme, components = witness.signing_identity(restricted)
        self.assertEqual(scheme, 'RSA')
        general = subprocess.run(['openssl', 'rsa', '-RSAPublicKey_in', '-inform', 'DER',
                                  '-pubout', '-outform', 'DER'], input=components,
                                 check=True, capture_output=True).stdout
        self.assertNotEqual(restricted, general)
        self.assertEqual(witness.signing_identity(general), (scheme, components))
        with self.assertRaisesRegex(ValueError, 'cannot qualify'):
            witness.signing_identity(b'no public key')

    def test_reviewed_historical_collectors_remain_unbound(self):
        _, replay = self.acquire()
        current = json.loads(replay.archive.read_bytes())
        for old_collector in witness.V1_COLLECTORS:
            envelope = copy.deepcopy(current)
            legacy = envelope['statement']
            legacy['purpose'] = witness.V1_FORMAT
            legacy['witness_collector_sha256'] = old_collector
            del legacy['proof_selection']

            def publish():
                raw = witness.gate.canonical(envelope)
                replay.archive.write_bytes(raw)
                replay.expected_sha256 = witness.offer.sha(raw)

            publish()
            with self.assertRaisesRegex(ValueError, 'signature'):
                witness.qualify(replay)
            message = self.root / 'historical-test-statement'
            witness.gate.write_receipt(message, legacy, self.cap.observer_signing_key, replay.observer_key)
            envelope['signature_hex'] = Path(str(message) + '.sig').read_bytes().hex()
            publish()
            observed = witness.qualify(replay)
            self.assertEqual(observed['operation'], 'historical_replay')
            self.assertFalse(observed['capture_proof_selection_bound'])
            self.assertNotIn('proof_selection', observed['observer_endorsement'])
            strict = copy.copy(replay)
            strict.expected_qualification_sha256 = current['statement']['proof_selection']['qualification_sha256']
            with self.assertRaisesRegex(ValueError, 'did not sign'):
                witness.qualify(strict)
            legacy['proof_selection'] = current['statement']['proof_selection']
            publish()
            with self.assertRaisesRegex(ValueError, 'does not identify'):
                witness.qualify(replay)

    def test_selection_binds_the_report_fields_locations_and_inputs(self):
        observed, replay = self.acquire()
        self.assertTrue(observed['capture_proof_selection_bound'])
        record = observed['observer_endorsement']['proof_selection']
        wire = json.dumps(self.last_report, sort_keys=True, separators=(',', ':')).encode() + b'\n'
        self.assertEqual(record['qualification_sha256'], hashlib.sha256(wire).hexdigest())
        for name, table in [('proof_map', {'/application/proof_sha256': '4'*64}),
                            ('evidence_map', {'proof/example/evidence.json': '4'*64})]:
            encoded = json.dumps(table, sort_keys=True, separators=(',', ':')).encode()
            self.assertEqual(record[name+'_sha256'], hashlib.sha256(encoded).hexdigest())
            self.assertEqual(record[name+'_count'], 1)
        base = self.selection
        replay.expected_qualification_sha256 = record['qualification_sha256']
        self.assertTrue(witness.qualify(replay)['capture_proof_selection_bound'])
        changes = {
            'same digest at different output': {'moved': base['application'], 'evidence_sha256': base['evidence_sha256']},
            'different evidence path': dict(base, evidence_sha256={'other.json': '4'*64}),
            'changed evidence digest': dict(base, evidence_sha256={'proof/example/evidence.json': '5'*64}),
            'changed qualification claim': dict(base, application=dict(base['application'], requires_trusted_clock=False)),
        }
        for why, replacement in changes.items():
            with self.subTest(why=why), patch.object(witness.tcp, 'replay', side_effect=AssertionError('replayed socket')):
                self.selection = replacement
                with self.assertRaisesRegex(ValueError, 'signed proof selection differs'):
                    witness.qualify(replay)
        self.selection = base
        self.cap.archive = self.root/'second-witness'
        self.cap.expected_qualification_sha256 = '0'*64
        with patch.object(witness.tcp, 'capture', side_effect=AssertionError('opened the relay')):
            with self.assertRaisesRegex(ValueError, 'independently selected qualification'):
                witness.qualify(self.cap)
        self.assertFalse(self.cap.archive.exists())

    def test_same_release_content_under_another_key_and_role_substitutions(self):
        observed, replay = self.acquire()
        self.sign_release('other')
        raw = witness.gate.verify_signature(self.receipt, self.root/'other.pub')
        self.assertEqual(observed['release']['signed_release_sha256'], witness.offer.sha(raw))
        for op, obs in [('other', 'observer'), ('operator', 'other'), ('observer', 'operator')]:
            with self.subTest(op=op, obs=obs):
                replay.verification_key, replay.observer_key = self.root/(op+'.pub'), self.root/(obs+'.pub')
                with self.assertRaisesRegex(ValueError, 'selected keys'):
                    witness.qualify(replay)

    def test_mutated_endorsement_archive_or_signature(self):
        _, replay = self.acquire()
        orig = json.loads(self.cap.archive.read_bytes())
        for kind, message in [('pin', 'independently retained'), ('capture', 'does not identify'),
                              ('signed', 'signature'), ('selection', 'signature'), ('wrapper', 'does not identify'),
                              ('profile', 'signed proof selection differs')]:
            with self.subTest(kind=kind):
                envelope = copy.deepcopy(orig)
                args = copy.copy(replay)
                if kind in ('pin', 'capture', 'signed'):
                    envelope['archive']['session']['relay'] = 'localhost:8444'
                if kind == 'signed':
                    envelope['statement']['socket_archive_sha256'] = witness.gate.fingerprint(envelope['archive'])
                if kind == 'selection':
                    envelope['statement']['proof_selection']['qualification_sha256'] = '0'*64
                if kind == 'wrapper':
                    envelope['statement']['witness_collector_sha256'] = 'f'*64
                if kind == 'profile':
                    args.service_profile = 'framed'
                wire = witness.gate.canonical(envelope)
                args.archive.write_bytes(wire)
                if kind != 'pin':
                    args.expected_sha256 = witness.offer.sha(wire)
                with self.assertRaisesRegex(ValueError, message):
                    witness.qualify(args)

    def test_capture_requires_matching_independent_credentials_before_opening_relay(self):
        with patch.object(witness.tcp, 'capture', side_effect=AssertionError('consumed connection')):
            self.cap.observer_signing_key = self.root/'other.priv'
            with self.assertRaisesRegex(ValueError, 'observer signing key'):
                witness.qualify(self.cap)
            self.cap.observer_key = self.cap.verification_key
            with self.assertRaisesRegex(ValueError, 'distinct release and observer keys'):
                witness.qualify(self.cap)
            self.assertFalse(self.cap.archive.exists())

    def test_selected_release_pin_and_new_destination_before_relay(self):
        self.cap.expected_release_sha256 = '0' * 64
        with patch.object(witness.tcp, 'capture', side_effect=AssertionError('consumed connection')):
            with self.assertRaisesRegex(ValueError, 'selected release digest'):
                witness.qualify(self.cap)
            self.cap.archive.write_bytes(b'pre-existing archive')
            with self.assertRaisesRegex(ValueError, 'new witness path'):
                witness.qualify(self.cap)
            self.assertEqual(self.cap.archive.read_bytes(), b'pre-existing archive')

    def test_failed_check_cannot_publish_a_witness(self):
        with framing.relay_fixture() as (relay, _, errors):
            self.cap.relay = relay
            with patch.object(witness.tcp, 'replay', side_effect=ValueError('clock window test refusal')):
                with self.assertRaisesRegex(ValueError, 'clock window'):
                    witness.qualify(self.cap)
        self.assertEqual(errors, [])
        self.assertFalse(self.cap.archive.exists())


if __name__ == '__main__':
    unittest.main()
