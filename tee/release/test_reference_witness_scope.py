"""Distinguish the public reference-case length from a length delivered by the observer."""
import copy
import hashlib
import json
from pathlib import Path
import unittest

import gate
import observer_tcp_returns as tcp
import qualify_client_session as session


class ReferenceWitnessScopeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = gate.ROOT
        archive = json.loads((root / 'assurance/evidence/reference-release-profiles.json').read_bytes())
        entry = archive['observer_reference_exercise']
        fixture = (root / entry['public_fixture']).read_bytes()
        if hashlib.sha256(fixture).hexdigest() != entry['public_fixture_sha256']:
            raise ValueError('different public TCP recording')
        cls.recordings = json.loads(fixture)['profiles']
        cls.profiles = archive['qualification']['profiles']
        cls.receipt = json.loads((root / entry['receipt']).read_bytes())['profiles']

    def test_public_prediction_and_first_observer_return(self):
        # This calculation uses only the collector's one public workload, before examining either recording.
        prompt = tcp.observer.PUBLIC_CASE['prompt'].encode('utf-8')
        expected_length = 8 + len(prompt) + 25
        expected_header = expected_length.to_bytes(4, 'big')
        self.assertEqual(expected_header, bytes.fromhex('0000002f'))
        self.assertEqual(tcp.observer.BOUNDS[4], (expected_length, expected_length))
        self.assertEqual(set(self.recordings), {'original', 'framed'})

        for name, case in self.recordings.items():
            with self.subTest(profile=name):
                observed = case['observation']
                frames = []
                for phase, direction, field in zip(observed['phases'], session.DIRECTIONS,
                                                    tcp.observer.PAYLOAD_FIELDS, strict=True):
                    body = bytes.fromhex(observed[field])
                    self.assertEqual(len(body), phase['length'])
                    wire = phase['length'].to_bytes(4, 'big') + body
                    frames.append(dict(phase=phase['name'], direction=direction, wire_hex=wire.hex()))

                result = tcp.replay(case['tcp_returns'], frames)
                self.assertEqual(result['actor'], 'trusted_client_host_observer')
                self.assertEqual(bytes.fromhex(frames[4]['wire_hex'])[:4], expected_header)
                # Locate the actual raw request rows by occurrence. Repeated equal values in other phases do not count.
                cursor = 0
                for phase in result['phases'][:4]:
                    cursor += sum(len(phase[k]) for k in ('header_recv_returns', 'payload_recv_returns', 'frame_send_returns'))
                request = result['phases'][4]
                self.assertEqual(request['phase'], 'request')
                rows = case['tcp_returns']['calls']
                last_header = cursor + len(request['header_recv_returns']) - 1
                first_send = last_header + 1 + len(request['payload_recv_returns'])
                self.assertEqual(rows[cursor][:3], [tcp.CLIENT, 'recv', 4])
                self.assertEqual(sum(request['header_recv_returns']), 4)
                self.assertEqual(rows[last_header + 1][:3], [tcp.CLIENT, 'recv', expected_length])
                self.assertLessEqual(rows[last_header][5], rows[last_header + 1][4])
                self.assertEqual(sum(request['payload_recv_returns']), expected_length)
                self.assertEqual(rows[first_send][:3], [tcp.RELAY, 'send', 4 + expected_length])
                self.assertLessEqual(rows[first_send - 1][5], rows[first_send][4])
                for extra in ('client_allocation_delivery', 'issuer_enrollment'):
                    with self.assertRaisesRegex(ValueError, 'incomplete observer TCP return trace'):
                        tcp.replay({**case['tcp_returns'], extra: True}, frames)
                changed = copy.deepcopy(case['tcp_returns'])
                changed['calls'][cursor][0] = 'client_allocator'
                with self.assertRaisesRegex(ValueError, 'different observer leg'):
                    tcp.replay(changed, frames)

    def test_report_data_binds_challenge_and_public_key(self):
        for name, case in self.recordings.items():
            with self.subTest(profile=name):
                profile = self.profiles[name]
                selected = {**profile, 'eif_byte_measurements': {
                    'bootstrap_components': profile['boot_components'], 'measurements': profile['pcrs'],
                    'customer_ramdisk_files': {'rootfs/service': profile['service'], 'rootfs/model.bf16': profile['model']}}}
                challenge = bytes.fromhex(case['observation']['challenge'])
                offer = bytes.fromhex(case['observation']['offer'])
                checked = session.measured_offer(selected, challenge, offer)
                facts = case['generator']
                self.assertEqual(facts['approval']['responder_key'], offer[4:36].hex())
                self.assertEqual(facts['approval']['challenge'], challenge.hex())
                self.assertEqual(checked['document_sha256'], hashlib.sha256(offer[176:]).hexdigest())
                self.assertEqual(checked['approved_report_data'], self.receipt[name]['report_data'])
                self.assertEqual(checked['approved_measurement'], self.receipt[name]['approved_measurement'])
                self.assertEqual(checked['eif']['sha256'], self.receipt[name]['eif_sha256'])
                for which in ('challenge', 'responder_key'):
                    nonce, message = bytearray(challenge), bytearray(offer)
                    if which == 'challenge':
                        nonce[0] ^= 1
                    else:
                        message[4] ^= 1
                    changed = session.measured_offer(selected, bytes(nonce), bytes(message))
                    self.assertNotEqual(changed['approved_report_data'], checked['approved_report_data'])
                    self.assertEqual(changed['approved_measurement'], checked['approved_measurement'])
