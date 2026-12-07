"""Exercise archival orchestration with public fixture bytes and a stub verifier."""
import copy
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import qualify_client_session as session
import test_observe_client_session as framing


class SessionArchiveTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.policy = self.root / 'client-policy.json'
        self.policy.write_bytes(b'test policy')
        self.client = self.root / 'original-client'
        self.client.write_bytes(b'test client')
        self.helper = self.root / 'original-verifier'
        self.helper.write_bytes(b'test verifier')
        self.path = self.root / 'session.json'
        reference = json.loads((session.gate.ROOT / session.release.QWEN).read_bytes())
        case = {k: reference[k] for k in session.observer.PUBLIC_CASE}
        self.selected = dict(signed_release_sha256='ab' * 32, service_profile='framed',
                             client_policy_sha256=session.gate.digest(self.policy),
                             trusted_client=session.gate.record(self.client), public_reference_case=case)
        doc = (session.gate.ROOT / 'tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin').read_bytes()
        payload = b'ZTO1' + bytes(168) + len(doc).to_bytes(4, 'big') + doc
        body = bytes(range(36))
        lengths = [32, len(payload), 48, 48, 47, len(body), 32]
        phases = [dict(name=name, length=n, at=10+i) for i, (name, n) in
                  enumerate(zip(session.observer.PHASE_NAMES, lengths, strict=True))]
        self.observation = dict(started_at=9, offer_ready_at=10, finished_at=17, phases=phases, offer=payload,
                                answer=case['completed_response'], challenge=bytes(range(32)),
                                first_flight=bytes(range(48)), second_flight=bytes(reversed(range(48))),
                                request_ciphertext=bytes(range(47)),
                                response_ciphertext=body, receipt=hashlib.sha256(body).digest())

    def observe(self, client, policy, case, relay, timeout):
        self.assertNotEqual(client, self.client)
        self.assertNotEqual(policy, self.policy)
        self.assertEqual(client.read_bytes(), self.client.read_bytes())
        self.assertEqual(policy.read_bytes(), self.policy.read_bytes())
        self.assertEqual((case, relay, timeout), (self.selected['public_reference_case'], 'localhost:22', 5))
        return copy.deepcopy(self.observation)

    def verify(self, binary, policy, policy_sha, challenge, when, payload):
        self.assertNotEqual(binary, self.helper)
        self.assertEqual(binary.read_bytes(), self.helper.read_bytes())
        self.assertEqual(session.gate.digest(policy), policy_sha)
        self.assertEqual((challenge, when, payload), (self.observation['challenge'], 11, self.observation['offer']))
        return {'stub_verification_time': when}

    def capture(self, pin=None):
        return session.capture(self.root, self.selected, self.client, self.helper, 'localhost:22',
                               self.path, 5, pin)

    def recorded(self):
        with patch.object(session.observer, 'observe', side_effect=self.observe), \
                patch.object(session.offer, 'verify_public_offer', side_effect=self.verify):
            result = self.capture(session.gate.digest(self.helper))
        self.assertEqual(result['archive_sha256'], session.gate.digest(self.path))
        return result

    def test_same_inputs_capture_and_offline_replay(self):
        captured = self.recorded()
        self.assertTrue(captured['capture_verifier_pin_checked'])
        self.assertEqual(captured['client_clock_window'], dict(earliest_unix_second=10, latest_unix_second=12))
        self.helper.write_bytes(b'independent test verifier')
        with patch.object(session.observer, 'observe', side_effect=AssertionError('replay opened a session')), \
                patch.object(session.offer, 'verify_public_offer', side_effect=self.verify):
            checked = session.replay(self.root, self.selected, self.helper, self.path, captured['archive_sha256'],
                                     session.gate.digest(self.helper))
        self.assertEqual(checked['approved_offer'], captured['approved_offer'])
        self.assertTrue(checked['receipt_matches_response_ciphertext'])
        self.assertNotEqual(checked['replay_verifier_sha256'], checked['capture_verifier_sha256'])
        self.assertTrue(checked['replay_verifier_pin_checked'])
        names = ('challenge', 'offer', 'first_flight', 'second_flight', 'request_ciphertext',
                 'response_ciphertext', 'receipt')
        directions = ('client-to-service', 'service-to-client') * 3 + ('client-to-service',)
        for index, (field, direction) in enumerate(zip(names, directions, strict=True)):
            body = self.observation[field]
            frame = checked['wire_frames'][index]
            self.assertEqual(frame, dict(phase=self.observation['phases'][index]['name'], direction=direction,
                                         forwarded_at_unix_second=10+index,
                                         wire_hex=(len(body).to_bytes(4, 'big') + body).hex()))
        self.assertEqual(captured['wire_frames'], checked['wire_frames'])

    def test_legacy_replay_cannot_supply_missing_wire_bytes(self):
        self.recorded()
        archive = json.loads(self.path.read_bytes())
        archive['format'] = session.LEGACY_FORMAT
        with self.assertRaisesRegex(ValueError, 'format'):
            session.checked_archive(session.gate.canonical(archive), self.selected)
        for key in ('first_flight', 'second_flight', 'request_ciphertext'):
            del archive[key]
        self.path.write_bytes(session.gate.canonical(archive))
        with patch.object(session.offer, 'verify_public_offer', side_effect=self.verify):
            result = session.replay(self.root, self.selected, self.helper, self.path, session.gate.digest(self.path))
        self.assertIsNone(result['wire_frames'])
        self.assertTrue(result['receipt_matches_response_ciphertext'])
        archive['format'] = session.FORMAT
        with self.assertRaisesRegex(ValueError, 'format'):
            session.checked_archive(session.gate.canonical(archive), self.selected)

    def test_capture_then_replay_every_forwarded_frame_on_one_connection(self):
        self.client.write_text(f'#!{sys.executable}\n' + framing.CLIENT)
        self.selected['trusted_client'] = session.gate.record(self.client)
        digest = hashlib.sha256(framing.RESPONSE).digest()
        bodies = [framing.CHALLENGE, framing.OFFER, framing.FIRST, framing.SECOND,
                  framing.REQUEST, framing.RESPONSE, digest]
        with patch.object(session.offer, 'verify_public_offer', return_value={'fixture': True}):
            with framing.relay_fixture() as (address, received, errors):
                captured = session.capture(self.root, self.selected, self.client, self.helper, address, self.path, 5)
            replayed = session.replay(self.root, self.selected, self.helper, self.path, captured['archive_sha256'])
        self.assertEqual(errors, [])
        self.assertEqual(received, bodies[::2])
        self.assertEqual([bytes.fromhex(frame['wire_hex']) for frame in replayed['wire_frames']],
                         [framing.packet(body) for body in bodies])
        self.assertEqual(captured['wire_frames'], replayed['wire_frames'])

    def test_optional_replay_checks_each_distinct_second_on_identical_bytes(self):
        self.recorded()
        archive = json.loads(self.path.read_bytes())
        for width in (0, 4, 330, 331):
            low = 10
            at = low + min(1, width)
            archive['phases'][1]['at'] = at
            for row in archive['phases'][2:]:
                row['at'] = low + width
            archive['finished_at'] = low + width
            self.path.write_bytes(session.gate.canonical(archive))
            def check():
                return session.replay(self.root, self.selected, self.helper, self.path, session.gate.digest(self.path),
                                      verify_clock_window=True)
            with self.subTest(width=width), patch.object(session.offer, 'verify_public_offer', return_value={}) as helper:
                if width > 330:
                    with self.assertRaisesRegex(ValueError, 'freshness interval'):
                        check()
                    self.assertEqual(helper.call_count, 1)
                    continue
                self.assertTrue(check()['offer_verified_at_every_clock_window_second'])
                args = [v.args for v in helper.call_args_list]
                self.assertEqual(sorted(call[4] for call in args), list(range(low, low + width + 1)))
                self.assertTrue(all(call[:4] == args[0][:4] and call[5] == self.observation['offer'] for call in args))
            if width == 4:
                def reject_interior(*args):
                    if args[4] == low + 2:
                        raise ValueError('rejected at interior second')
                    return {}
                with patch.object(session.offer, 'verify_public_offer', side_effect=reject_interior):
                    with self.assertRaisesRegex(ValueError, 'interior second'):
                        check()

    def test_refuse_changed_inputs_before_connecting(self):
        with patch.object(session.observer, 'observe', side_effect=AssertionError('used a relay')):
            with self.assertRaisesRegex(ValueError, 'verifier snapshot'):
                self.capture('0' * 64)
            self.path.write_bytes(b'prior observation')
            with self.assertRaisesRegex(ValueError, 'new archive path'):
                self.capture()
            self.assertEqual(self.path.read_bytes(), b'prior observation')
            self.path.unlink()
            self.client.write_bytes(b'other client')
            with self.assertRaisesRegex(ValueError, 'trusted client changed'):
                self.capture()
            self.policy.write_bytes(b'other policy')
            with self.assertRaisesRegex(ValueError, 'policy changed'):
                self.capture()
        self.assertFalse(self.path.exists())

    def test_rejected_offer_or_incomplete_session_never_published(self):
        with patch.object(session.observer, 'observe', side_effect=self.observe), \
                patch.object(session.offer, 'verify_public_offer', side_effect=ValueError('rejected')):
            with self.assertRaisesRegex(ValueError, 'rejected'):
                self.capture()
        with patch.object(session.observer, 'observe', side_effect=TimeoutError), \
                patch.object(session.offer, 'verify_public_offer') as verify:
            with self.assertRaises(TimeoutError):
                self.capture()
            verify.assert_not_called()
        self.assertFalse(self.path.exists())

    def test_replay_rejects_changed_digest_or_mixed_archive(self):
        digest = self.recorded()['archive_sha256']
        data = self.path.read_bytes()
        record = json.loads(data)
        with patch.object(session.offer, 'verify_public_offer') as verify:
            self.path.write_bytes(data + b' ')
            with self.assertRaisesRegex(ValueError, 'retained digest'):
                session.replay(self.root, self.selected, self.helper, self.path, digest)
            with self.assertRaisesRegex(ValueError, 'format'):
                session.checked_archive(data + b' ', self.selected)
            for path, changed in [
                (['release','trusted_client_sha256'], 'ff' * 32), (['public_case','token_limit'], True),
                (['phases',2,'name'], 'second'), (['offer_ready_at'], 9), (['offer_ready_at'], 12),
                (['offer_ready_at'], False), (['finished_at'], 15), (['phases',4,'at'], 0),
                (['phases',4,'length'], True), (['phases',5,'length'], 37),
                (['phases',1,'length'], session.offer.OFFER_LIMIT+1),
                (['answer'], 'other answer'), (['receipt'], 'ff' * 32), (['response_ciphertext'], '00' * 36),
                (['challenge'], 'AB' * 32), (['offer'], '00'), (['unrecognized'], 1),
                (['first_flight'], '00' * 47), (['second_flight'], 'GG' * 48), (['request_ciphertext'], 47),
            ]:
                altered = copy.deepcopy(record)
                item = altered
                for key in path[:-1]:
                    item = item[key]
                item[path[-1]] = changed
                with self.subTest(path=path, changed=changed), self.assertRaises(ValueError):
                    session.check_offer(self.helper, self.policy, self.selected, session.gate.canonical(altered))
            verify.assert_not_called()

    def test_approved_offer_matches_the_measured_release_and_rust_binding(self):
        values_path = session.gate.ROOT / 'tee/nitro/examples/verify-public-offer/measured-offer-test-values.json'
        values = json.loads(values_path.read_bytes())
        service = dict(sha256='e1'*32, bytes=100)
        model = dict(sha256='a2'*32, bytes=1_192_099_840)
        kernel = dict(sha256='99'*32, bytes=1000)
        pcrs = {f'PCR{i}': f'{i+1:02x}'*48 for i in range(3)}
        self.selected.update(service=service, model=model, tokenizer_sha256='b3'*32, pcrs=pcrs,
                             eif=dict(sha256='14'*32, bytes=1024), eif_byte_measurements={
            'measurements': pcrs, 'bootstrap_components': {'kernel': kernel},
            'customer_ramdisk_files': {'rootfs/service': service, 'rootfs/model.bf16': model}})
        fields = bytes.fromhex(service['sha256'] + model['sha256'] + self.selected['tokenizer_sha256'] +
                               values['configuration_sha256'])
        doc = self.observation['offer'][176:]
        header = b'ZTO1' + bytes.fromhex('42'*32) + fields + (16392).to_bytes(4,'big') + (61440).to_bytes(4,'big')
        self.observation.update(challenge=bytes.fromhex('51'*32), offer=header+len(doc).to_bytes(4,'big')+doc)
        captured = self.recorded()
        with patch.object(session.offer, 'verify_public_offer', side_effect=self.verify):
            replayed = session.replay(self.root, self.selected, self.helper, self.path, captured['archive_sha256'])
        projection = replayed['measured_offer']
        self.assertEqual(projection, captured['measured_offer'])
        self.assertEqual({k: projection[k] for k in values}, values)
        self.assertEqual((projection['kernel'], projection['service'], projection['pcrs']), (kernel, service, pcrs))
        self.assertEqual(projection['document_sha256'], hashlib.sha256(doc).hexdigest())

        # The caller can use these bytes only after the offer verifier approves them.
        with patch.object(session.offer, 'verify_public_offer', side_effect=ValueError('offer rejected')), \
                patch.object(session, 'measured_offer') as projection:
            with self.assertRaisesRegex(ValueError, 'offer rejected'):
                session.replay(self.root, self.selected, self.helper, self.path, captured['archive_sha256'])
            projection.assert_not_called()
        for index in (0, 36, 68, 100, 132, 164, 168, 175):
            changed = bytearray(self.observation['offer'])
            changed[index] ^= 1
            with self.subTest(index=index), self.assertRaisesRegex(ValueError, 'measured release and channel'):
                session.measured_offer(self.selected, self.observation['challenge'], bytes(changed))
        for name in ('rootfs/service', 'rootfs/model.bf16'):
            files = self.selected['eif_byte_measurements']['customer_ramdisk_files']
            with self.subTest(file=name), patch.dict(files, {name: kernel}), self.assertRaisesRegex(ValueError, 'session inputs'):
                session.measured_offer(self.selected, self.observation['challenge'], self.observation['offer'])
        with patch.dict(self.selected, pcrs={**pcrs, 'PCR1': 'ff'*48}), self.assertRaisesRegex(ValueError, 'session inputs'):
            session.measured_offer(self.selected, self.observation['challenge'], self.observation['offer'])

    def test_cli_selects_signed_eif_before_capture_and_replay(self):
        for mode, extra in [('capture', ['--relay', 'localhost:22']), ('replay', ['--expected-sha256', 'f'*64])]:
            args = ['qualify_client_session', mode, '--directory', str(self.root), '--verification-key', 'key',
                    '--service-profile', 'framed', '--trusted-client', str(self.client), '--offer-verifier',
                    str(self.helper), '--archive', str(self.path), *extra]
            with patch.object(sys, 'argv', args), patch.object(session.release, 'validate',
                    side_effect=ValueError('unselected release')) as validate, patch.object(session, mode) as operation, \
                    patch.object(sys, 'stderr'), self.assertRaises(SystemExit):
                session.main()
            validate.assert_called_once_with(self.root, Path('key'), self.client, 'framed', verify_eif_payloads=True,
                                             verify_eif_bootstrap=False)
            operation.assert_not_called()
            with patch.object(sys, 'argv', args + ['--verify-eif-bootstrap']), \
                    patch.object(session.release, 'validate', side_effect=ValueError('different kernel')) as validate, \
                    patch.object(session, mode) as operation, patch.object(sys, 'stderr'), self.assertRaises(SystemExit):
                session.main()
            validate.assert_called_once_with(self.root, Path('key'), self.client, 'framed', verify_eif_payloads=True,
                                             verify_eif_bootstrap=True)
            operation.assert_not_called()

        # Check the public CLI actually enables the exhaustive historical replay.
        with patch.object(sys, 'argv', args + ['--verify-client-clock-window']), \
                patch.object(session.release, 'validate', return_value=self.selected), \
                patch.object(session, 'replay', return_value={}) as replay, patch('builtins.print'):
            session.main()
        self.assertTrue(replay.call_args.kwargs['verify_clock_window'])


if __name__ == '__main__':
    unittest.main()
