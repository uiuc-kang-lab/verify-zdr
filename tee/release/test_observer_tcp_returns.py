"""Check the collector's precise socket-return boundary with public local fixtures."""
import copy
import hashlib
import json
import math
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import observer_tcp_returns as tcp
import qualify_observer_tcp_returns as audit
import test_observe_client_session as framing


class SocketStub:
    def __init__(self, incoming):
        self.incoming = memoryview(incoming)
        self.sent = bytearray()

    def settimeout(self, _timeout):
        pass

    def recv(self, demand):
        n = min(demand, 3, len(self.incoming))
        part = bytes(self.incoming[:n])
        self.incoming = self.incoming[n:]
        return part

    def send(self, data):
        n = min(len(data), 5)
        self.sent.extend(data[:n])
        return n


class ObservedReturnsTests(unittest.TestCase):
    def fixture(self):
        bodies = [framing.CHALLENGE, framing.OFFER, framing.FIRST, framing.SECOND,
                  framing.REQUEST, framing.RESPONSE, hashlib.sha256(framing.RESPONSE).digest()]
        wires = [framing.packet(body) for body in bodies]
        frames = [{'direction': d, 'phase': n, 'wire_hex': buf.hex()} for n, d, buf in
                  zip(tcp.observer.PHASE_NAMES, audit.session.DIRECTIONS, wires, strict=True)]
        log = tcp.Log()
        a, b = SocketStub(b''.join(wires[::2])), SocketStub(b''.join(wires[1::2]))
        # Real shared frame loop, deterministic short reads/writes at its socket interface.
        deadline = tcp.time.monotonic() + 10
        client = tcp.ObservedSocket(a, tcp.CLIENT, log, deadline)
        relay = tcp.ObservedSocket(b, tcp.RELAY, log, deadline)
        tcp.observer._forward_session(client, relay, deadline)
        tcp.observer._expect_eof(client, deadline)
        self.assertEqual(a.sent, b''.join(wires[1::2]))
        self.assertEqual(b.sent, b''.join(wires[::2]))
        return frames, log.archive()

    def test_exact_partial_reads_and_sends(self):
        frames, trace = self.fixture()
        result = tcp.replay(trace, frames)
        self.assertEqual(result['phases'][0]['header_recv_returns'], [3, 1])
        self.assertEqual(result['phases'][0]['frame_send_returns'], [5] * 7 + [1])
        self.assertEqual(result['phases'][1]['receive_socket'], tcp.RELAY)
        self.assertEqual(len(result['observer_monotonic_brackets_ns']), result['total_calls'])
        self.assertEqual(result['last_call'], dict(socket=tcp.CLIENT, method='recv', demand=1, returned=0))

    def test_actor_method_demand_cuts_and_byte_identity(self):
        frames, trace = self.fixture()
        for index, field, value in [(0, 0, tcp.RELAY), (0, 1, 'send'), (0, 2, 3), (0, 3, 0),
                                    (0, 2, True), (0, 4, -1), (0, 5, True), (1, 4, -1), (1, 3, 2), (-1, 0, tcp.RELAY), (-1, 2, 0), (-1, 3, 1)]:
            mutated = copy.deepcopy(trace)
            mutated['calls'][index][field] = value
            with self.subTest(index=index, field=field), self.assertRaises(ValueError):
                tcp.replay(mutated, frames)
        for calls in [trace['calls'][:-1], trace['calls'] + ['finished'], trace['calls'] + [None]]:
            with self.assertRaises(ValueError):
                tcp.replay({**trace, 'calls': calls}, frames)
        for field, value in [('phase', 'first'), ('direction', 'service-to-client')]:
            with self.assertRaisesRegex(ValueError, 'phase or direction'):
                tcp.replay(trace, [{**frames[0], field: value}, *frames[1:]])
        changed = copy.deepcopy(trace)
        changed['calls'][0][4] = 0
        changed['calls'][0][5] = 0
        with self.assertRaisesRegex(ValueError, 'commitment'):
            tcp.replay(changed, frames)
        # The same lengths and order used with different public wire bytes must fail.
        frames[3]['wire_hex'] = frames[3]['wire_hex'][:-2] + 'ff'
        with self.assertRaisesRegex(ValueError, 'commitment'):
            tcp.replay(trace, frames)
        with self.assertRaises(ValueError):
            tcp.replay(trace, None)

    def test_live_loopback_and_independent_archive_pin(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            client, policy, helper, archive = [base / s for s in ('client', 'client-policy.json', 'helper', 'socket.json')]
            client.write_text(f'#!{sys.executable}\n' + framing.CLIENT)
            client.chmod(0o700)
            policy.write_text('ordinary')
            helper.write_text('fixture only')
            pin = audit.gate.digest(helper)
            selected = {'signed_release_sha256': 'ab' * 32, 'service_profile': 'original',
                        'client_policy_sha256': audit.gate.digest(policy), 'trusted_client': audit.gate.record(client),
                        'public_reference_case': dict(tcp.observer.PUBLIC_CASE)}
            # Only the offer-verifier verdict is stubbed; no test authority is used by the CLI.
            with patch.object(audit.offer, 'verify_public_offer', return_value={'fixture': True}) as verify:
                with framing.relay_fixture() as (relay, seen, errors):
                    result = audit.capture(base, selected, client, helper, pin, relay, archive, 6)
                self.assertEqual(errors, [])
                self.assertEqual(seen, [framing.CHALLENGE, framing.FIRST, framing.REQUEST,
                                        hashlib.sha256(framing.RESPONSE).digest()])
                replay = audit.replay(base, selected, helper, pin, archive, result['socket_archive_sha256'],
                                      check_clock=True)
                self.assertEqual(replay['observer_returns'], result['observer_returns'])
                self.assertEqual(replay['wire_frames'], result['wire_frames'])
                self.assertTrue(replay['offer_verified_at_every_clock_window_second'])
                self.assertTrue(verify.called)
                with self.assertRaisesRegex(ValueError, 'independently retained'):
                    audit.replay(base, selected, helper, pin, archive, '0' * 64, check_clock=False)
                with self.assertRaisesRegex(ValueError, 'signed release'):
                    audit.replay(base, {**selected, 'service_profile': 'framed'}, helper, pin, archive,
                                result['socket_archive_sha256'], check_clock=False)
                original = json.loads(archive.read_bytes())
                for change, error in [('leg', 'leg'), ('capture_pin', 'same pinned'),
                                      ('collector', 'sources'), ('old_session', 'complete v2')]:
                    mutated = copy.deepcopy(original)
                    if change == 'leg':
                        mutated['tcp_returns']['calls'][0][0] = tcp.RELAY
                    elif change == 'capture_pin':
                        mutated['session']['capture_verifier_sha256'] = 'bb' * 32
                    elif change == 'collector':
                        mutated['collector_sources_sha256'].clear()
                    else:
                        mutated['session']['format'] = audit.session.LEGACY_FORMAT
                    archive.write_bytes(audit.gate.canonical(mutated))
                    with self.subTest(change=change), self.assertRaisesRegex(ValueError, error):
                        audit.replay(base, selected, helper, pin, archive, audit.gate.digest(archive), check_clock=False)
                archive.unlink()
                with patch.object(audit.offer, 'verify_public_offer', side_effect=ValueError('offer rejection')):
                    with framing.relay_fixture() as (relay, _, _), self.assertRaisesRegex(ValueError, 'offer rejection'):
                        audit.capture(base, selected, client, helper, pin, relay, archive, 6)
                self.assertFalse(archive.exists())

    def test_outstanding_or_failed_call_has_no_return_row(self):
        stream = SocketStub(b'')
        log = tcp.Log()
        watched = tcp.ObservedSocket(stream, tcp.CLIENT, log, tcp.time.monotonic() + 1)
        def waiting(_):
            self.assertEqual(log.rows, [])
            raise TimeoutError('local fixture wait expired')
        with patch.object(stream, 'recv', side_effect=waiting), self.assertRaises(TimeoutError):
            watched.recv(1)
        self.assertEqual(log.rows, [])
        self.assertEqual(watched.recv(1), b'')
        self.assertEqual(log.rows[0][:4], [tcp.CLIENT, 'recv', 1, 0])

    def test_normal_cli_checks_signed_eif_and_selected_client_before_capture_or_replay(self):
        shared = ['--directory', 'release', '--verification-key', 'operator.pub', '--trusted-client', 'client',
                  '--offer-verifier', 'helper', '--expected-verifier-sha256', 'aa'*32,
                  '--service-profile', 'original', '--archive', 'session.json']
        for mode, more in [('capture', ['--relay', '127.0.0.1:33']), ('replay', ['--expected-sha256', 'bb'*32])]:
            with self.subTest(mode=mode), patch.object(sys, 'argv', ['audit', mode, *shared, *more]), \
                 patch.object(audit.release, 'validate', side_effect=ValueError('unsigned fixture')) as validate, \
                 patch.object(audit, mode) as action, patch('sys.stderr'), self.assertRaises(SystemExit):
                try:
                    audit.main()
                finally:
                    validate.assert_called_once_with(Path('release'), Path('operator.pub'), Path('client'), 'original',
                                                     verify_eif_payloads=True, verify_eif_bootstrap=True)
                    action.assert_not_called()

    def test_invalid_timeout_precedes_connect(self):
        for timeout in (0, math.nan, math.inf):
            with self.assertRaisesRegex(ValueError, 'deadline'):
                tcp.observe(None, None, tcp.observer.PUBLIC_CASE, 'localhost:42', timeout)


if __name__ == '__main__':
    unittest.main()
