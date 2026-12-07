#!/usr/bin/env python3
"""Test separate public offer acquisition, receipt integrity and release selection."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch
import sys

import qualify_offer as audit


class Stream:
    def __init__(self, reply):
        self.reply = bytearray(reply)
        self.sent = bytearray()

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        pass

    def settimeout(self, seconds):
        assert seconds > 0

    def sendall(self, data):
        self.sent.extend(data)

    def recv(self, count):
        n = min(count, 3, len(self.reply))
        chunk = self.reply[:n]
        del self.reply[:n]
        return bytes(chunk)


class PublicOfferTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.policy = b'fixture policy'
        (self.root / 'client-policy.json').write_bytes(self.policy)
        self.tool = self.root / 'verifier'
        self.tool.write_bytes(b'fixture executable identity')
        self.archive = self.root / 'observed.json'
        self.selected = dict(signed_release_sha256='a' * 64, client_policy_sha256=audit.sha(self.policy),
                             service_profile='original')
        self.offer = (b'ZTO1' + b'K' * 32 + bytes(128) + (16_392).to_bytes(4, 'big')
                      + (61_440).to_bytes(4, 'big') + (1).to_bytes(4, 'big') + b'D')

    def helper(self, cmd, *, input, capture_output, timeout):
        # Verify the orchestration independently of the Rust signature tests.
        self.assertEqual(Path(cmd[0]).read_bytes(), self.tool.read_bytes())
        self.assertEqual(Path(cmd[1]).read_bytes(), self.policy)
        self.assertEqual(input, self.offer)
        value = dict(version=1, challenge=cmd[2], verification_time=int(cmd[3]), offer_sha256=audit.sha(input),
                     policy_sha256=audit.sha(self.policy), responder_key=(b'K' * 32).hex(),
                     max_request_bytes=16_392, max_response_bytes=61_440)
        return subprocess.CompletedProcess(cmd, 0, json.dumps(value).encode(), b'')

    def captured(self, **options):
        challenge = bytes(range(32))
        stream = Stream(len(self.offer).to_bytes(4, 'big') + self.offer + b'next protocol phase')
        with patch.object(audit.socket, 'create_connection', return_value=stream), \
             patch.object(audit.secrets, 'token_bytes', return_value=challenge), \
             patch.object(audit.time, 'time', side_effect=[1_800_000_000, 1_800_000_002]), \
             patch.object(audit.subprocess, 'run', side_effect=self.helper):
            result = audit.capture(self.root, self.selected, self.tool, 'localhost:8443', self.archive, 30, **options)
        self.assertEqual(stream.sent, len(challenge).to_bytes(4, 'big') + challenge)
        self.assertEqual(stream.reply, b'next protocol phase')
        return result

    def test_capture_and_historical_replay(self):
        capture = self.captured()
        data = self.archive.read_bytes()
        record = json.loads(data)
        self.assertEqual(record['release'], self.selected)
        self.assertEqual(bytes.fromhex(record['offer']), self.offer)
        self.assertEqual(capture['archive_sha256'], audit.sha(data))
        with patch.object(audit.time, 'time', side_effect=AssertionError('replay used the current time')), \
             patch.object(audit.socket, 'create_connection', side_effect=AssertionError('replay made a connection')), \
             patch.object(audit.subprocess, 'run', side_effect=self.helper):
            checked = audit.replay(self.root, self.selected, self.tool, self.archive, capture['archive_sha256'])
        self.assertEqual(checked['approved_offer'], capture['approved_offer'])
        self.assertEqual(checked['approved_offer']['verification_time'], record['received_at'])

    def test_independent_pin_applies_to_the_executed_snapshot(self):
        pin = audit.gate.digest(self.tool)
        with patch.object(audit, 'observe') as observe, patch.object(audit.subprocess, 'run') as run:
            with self.assertRaisesRegex(ValueError, 'verifier snapshot'):
                audit.capture(self.root, self.selected, self.tool, 'localhost:8443', self.archive, 30,
                              expected_verifier_sha256='0' * 64)
            observe.assert_not_called()
            run.assert_not_called()
            self.assertFalse(self.archive.exists())
        capture = self.captured(expected_verifier_sha256=pin)
        self.assertTrue(capture['capture_verifier_pin_checked'])
        self.tool.write_bytes(b'independently selected replay build')
        with patch.object(audit.subprocess, 'run') as run:
            with self.assertRaisesRegex(ValueError, 'verifier snapshot'):
                audit.replay(self.root, self.selected, self.tool, self.archive, capture['archive_sha256'],
                             expected_verifier_sha256=pin)
            run.assert_not_called()
        replay_pin = audit.gate.digest(self.tool)
        with patch.object(audit.subprocess, 'run', side_effect=self.helper):
            result = audit.replay(self.root, self.selected, self.tool, self.archive, capture['archive_sha256'],
                                  expected_verifier_sha256=replay_pin)
        self.assertTrue(result['replay_verifier_pin_checked'])
        self.assertEqual((result['capture_verifier_sha256'], result['replay_verifier_sha256']), (pin, replay_pin))

    def test_untrusted_archive_or_wrong_release_cannot_select_clock_or_binding(self):
        digest = self.captured()['archive_sha256']
        for selected in (dict(self.selected, service_profile='framed'),
                         dict(self.selected, signed_release_sha256='b' * 64)):
            with self.assertRaisesRegex(ValueError, 'selected release'):
                audit.replay(self.root, selected, self.tool, self.archive, digest)
        record = json.loads(self.archive.read_bytes())
        record['received_at'] += 1
        self.archive.write_bytes(audit.gate.canonical(record))
        with self.assertRaisesRegex(ValueError, 'retained digest'):
            audit.replay(self.root, self.selected, self.tool, self.archive, digest)
        record['issued_at'] = True
        data = audit.gate.canonical(record)
        self.archive.write_bytes(data)
        with self.assertRaisesRegex(ValueError, 'observation interval'):
            audit.replay(self.root, self.selected, self.tool, self.archive, audit.sha(data))

    def test_invalid_frame_limits_and_truncation(self):
        for frame, message in [(b'\x00\x00', 'closed'), (bytes(4), 'length'),
                               ((audit.OFFER_LIMIT + 1).to_bytes(4, 'big'), 'length'),
                               ((177).to_bytes(4, 'big') + bytes(176), 'closed')]:
            with self.subTest(message=message):
                with patch.object(audit.socket, 'create_connection', return_value=Stream(frame)), \
                     self.assertRaisesRegex(ValueError, message):
                    audit.observe('127.0.0.1:8443', 2)
        for timeout in (0, float('nan')):
            with self.assertRaisesRegex(ValueError, 'timeout'):
                audit.observe('localhost:8443', timeout)

    def test_capture_requires_new_path_and_snapshotted_signed_policy(self):
        self.archive.write_bytes(b'prior observation')
        with patch.object(audit, 'observe', side_effect=AssertionError('consumed an enclave')):
            with self.assertRaisesRegex(ValueError, 'new archive'):
                audit.capture(self.root, self.selected, self.tool, 'localhost:8443', self.archive, 30)
            self.assertEqual(self.archive.read_bytes(), b'prior observation')
            self.archive.unlink()
            (self.root / 'client-policy.json').write_bytes(b'changed')
            with self.assertRaisesRegex(ValueError, 'signed client policy'):
                audit.capture(self.root, self.selected, self.tool, 'localhost:8443', self.archive, 30)

    def test_rejection_and_mismatched_helper_result_leave_no_archive(self):
        for code, value, message in [(1, b'', 'rejected'), (0, b'{}', 'identify')]:
            with patch.object(audit, 'observe', return_value=(bytes(32), 1, 2, self.offer)), \
                 patch.object(audit.subprocess, 'run', return_value=subprocess.CompletedProcess([], code, value, b'')), \
                 self.assertRaisesRegex(ValueError, message):
                audit.capture(self.root, self.selected, self.tool, 'localhost:8443', self.archive, 30)
            self.assertFalse(self.archive.exists())

    def test_each_cli_mode_validates_signed_measured_payloads_first(self):
        for mode, extra in (('capture', ['--relay', 'localhost:8443']),
                            ('replay', ['--expected-sha256', 'a' * 64])):
            args = ['qualify_offer', mode, '--directory', str(self.root), '--verification-key', 'operator.pub',
                    '--trusted-client', 'client', '--service-profile', 'framed', '--offer-verifier', str(self.tool),
                    '--archive', str(self.archive), '--expected-verifier-sha256', 'c' * 64, *extra]
            with patch.object(sys, 'argv', args), \
                 patch.object(audit.release, 'validate', return_value=self.selected) as validate, \
                 patch.object(audit, mode, return_value={}) as operation, patch('builtins.print'):
                audit.main()
            validate.assert_called_once_with(self.root, Path('operator.pub'), Path('client'), 'framed',
                                             verify_eif_payloads=True)
            self.assertEqual(operation.call_args.args[1], self.selected)
            self.assertEqual(operation.call_args.kwargs['expected_verifier_sha256'], 'c' * 64)


if __name__ == '__main__':
    unittest.main()
