"""Loopback framing tests with inert public fixtures. No Nitro or Noise approval is modeled."""
from contextlib import contextmanager
import hashlib
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest.mock import patch

import observe_client_session as observation


CHALLENGE = bytes(range(32))
OFFER = b'o' * 177
FIRST = b'1' * 48
SECOND = b'2' * 48
REQUEST = b'q' * 47
RESPONSE = b'a' * 36


def packet(body):
    return len(body).to_bytes(4, 'big') + body


def exact(sock, n):
    result = b''
    while len(result) < n:
        part = sock.recv(n - len(result))
        if not part:
            raise EOFError('fixture closed early')
        result += part
    return result


def receive(sock):
    return exact(sock, int.from_bytes(exact(sock, 4), 'big'))


# Exercise process ownership, fixed stdin and stdout with inert byte frames.
CLIENT = '''
import hashlib, os, socket, sys
from pathlib import Path
policy, address, tokens = sys.argv[1:]
mode = Path(policy).read_text()
Path(policy + ".pid").write_text(str(os.getpid()))
assert tokens == "8" and sys.stdin.buffer.read() == b"What is 2 + 2?"
host, port = address.rsplit(":", 1)
assert host == "127.0.0.1"
def send(sock, body):
    sock.sendall(len(body).to_bytes(4, "big") + body)
def read(sock, n):
    data = b""
    while len(data) < n:
        part = sock.recv(n - len(data))
        if not part: sys.exit(3)
        data += part
    return data
def recv(sock):
    return read(sock, int.from_bytes(read(sock, 4), "big"))
if mode == "no-connect": sys.exit(4)
with socket.create_connection((host, int(port)), 3) as sock:
    send(sock, bytes(range(32)))
    assert recv(sock) == b"o" * 177
    send(sock, b"1" * 48)
    assert recv(sock) == b"2" * 48
    send(sock, b"q" * 47)
    response = recv(sock)
    send(sock, bytes(32) if mode == "wrong-receipt" else hashlib.sha256(response).digest())
    if mode == "client-tail": sock.sendall(b"X")
if mode == "wrong-output":
    sys.stdout.buffer.write(b"unexpected")
elif mode == "long-output":
    sys.stdout.buffer.write(b"2 + 2 = 4.!")
else:
    sys.stdout.buffer.write(b"2 + 2 = 4.")
sys.exit(1 if mode == "bad-exit" else 0)
'''


@contextmanager
def relay_fixture(mode='ordinary'):
    observed = []
    errors = []
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as listener:
        listener.bind(('127.0.0.1', 0))
        listener.listen(1)
        listener.settimeout(3)

        def run():
            try:
                with listener.accept()[0] as stream:
                    stream.settimeout(3)
                    observed.append(receive(stream))
                    if mode == 'stall':
                        stream.recv(1)  # observer must close on its global deadline
                        return
                    response = RESPONSE + (b'x' if mode == 'larger-response' else b'')
                    for reply in (OFFER, SECOND, response):
                        framed = packet(reply)
                        stream.sendall(framed[:2])
                        stream.sendall(framed[2:9])
                        stream.sendall(framed[9:])
                        observed.append(receive(stream))
                    # Keep the relay connection open. Only the observer can
                    # initiate teardown after forwarding the seventh frame.
                    if stream.recv(1):
                        raise AssertionError('observer forwarded a trailing byte')
            except Exception as error:
                errors.append(error)

        worker = threading.Thread(target=run, daemon=True)
        worker.start()
        try:
            yield f'127.0.0.1:{listener.getsockname()[1]}', observed, errors
        finally:
            worker.join(4)
            if worker.is_alive():
                raise AssertionError('loopback fixture failed to shut down')


class SessionObservationTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        self.client = root / 'public-framing-fixture'
        self.client.write_text(f'#!{sys.executable}\n' + CLIENT)
        self.client.chmod(0o700)
        self.policy = root / 'fixture-policy'
        self.policy.write_text('ordinary')

    def observe(self, relay, timeout=4):
        return observation.observe(self.client, self.policy, dict(observation.PUBLIC_CASE), relay, timeout)

    def test_client_completes_while_relay_waits_for_observer_to_close(self):
        with relay_fixture() as (relay, seen, errors):
            actual = self.observe(relay)
        digest = hashlib.sha256(RESPONSE).digest()
        self.assertEqual(errors, [])
        self.assertEqual(seen, [CHALLENGE, FIRST, REQUEST, digest])
        self.assertEqual(set(actual), {*observation.PAYLOAD_FIELDS, 'offer_ready_at',
                                       'phases', 'answer', 'started_at', 'finished_at'})
        self.assertEqual([actual[k] for k in observation.PAYLOAD_FIELDS],
                         [CHALLENGE, OFFER, FIRST, SECOND, REQUEST, RESPONSE, digest])
        self.assertEqual(actual['answer'], '2 + 2 = 4.')
        self.assertEqual([(p['name'], p['length']) for p in actual['phases']],
                         list(zip(observation.PHASE_NAMES, (32, 177, 48, 48, 47, 36, 32))))
        times = [actual['started_at'], *(p['at'] for p in actual['phases']), actual['finished_at']]
        times.insert(2, actual['offer_ready_at'])
        self.assertTrue(all(type(t) is int for t in times))
        self.assertEqual(times, sorted(times))

    def test_observation_second_matches_client_floor_at_the_boundary(self):
        epoch = 1_800_000_000
        for delta, whole in [(-1, epoch - 1), (0, epoch), (1, epoch)]:
            with patch.object(observation.time, 'time_ns', return_value=epoch * 1_000_000_000 + delta):
                self.assertEqual(observation._unix_second(), whole)

    def test_clock_must_bound_offer_before_and_after_forwarding(self):
        # started, challenge, whole offer ready, offer sent, first, second,
        # request, response, receipt, finished -- one trusted clock.
        for ready in (100, 104):
            with self.subTest(ready=ready), relay_fixture() as (relay, _, _):
                with patch.object(observation, '_unix_second', side_effect=[
                        100, 101, ready, 103, 104, 105, 106, 107, 108, 109]):
                    with self.assertRaisesRegex(ValueError, 'clock'):
                        self.observe(relay)

    def test_nonreference_input_or_timeout_rejected_before_network(self):
        with patch.object(socket, 'socket', side_effect=AssertionError('unexpected socket')):
            for field, bad in [('prompt', 'other'), ('token_limit', 8.0), ('completed_response', '')]:
                with self.subTest(field=field), self.assertRaisesRegex(ValueError, 'public reference case'):
                    observation.observe(self.client, self.policy, dict(observation.PUBLIC_CASE, **{field: bad}),
                                        '127.0.0.1:1', 1)
            for timeout in (0, float('inf'), float('nan')):
                with self.subTest(timeout=timeout), self.assertRaisesRegex(ValueError, 'timeout'):
                    self.observe('127.0.0.1:1', timeout)

    def test_child_exit_before_connection_never_opens_relay(self):
        self.policy.write_text('no-connect')
        with patch.object(observation, '_connect_relay', side_effect=AssertionError('unexpected relay')):
            with self.assertRaisesRegex(ValueError, 'before connecting'):
                self.observe('127.0.0.1:1')

    def test_matching_loopback_port_does_not_identify_a_different_process(self):
        with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as listener:
            listener.bind(('127.0.0.1', 0))
            listener.listen(1)
            with socket.create_connection(listener.getsockname()) as local, listener.accept()[0] as accepted:
                with subprocess.Popen([sys.executable, '-I', '-S', '-c', 'import sys; sys.stdin.read()'],
                                      stdin=subprocess.PIPE) as independent_child:
                    try:
                        self.assertEqual(local.getsockname(), accepted.getpeername())
                        with self.assertRaisesRegex(ValueError, 'selected client process'):
                            observation._require_child_peer(accepted, independent_child)
                    finally:
                        independent_child.stdin.close()

    def test_exit_answer_receipt_and_client_tail_each_gate_completion(self):
        for client_mode, relay_mode, reason in [
            ('wrong-output', 'ordinary', 'public reference answer'),
            ('long-output', 'ordinary', 'public reference answer'),
            ('bad-exit', 'ordinary', 'exit 1'),
            ('wrong-receipt', 'ordinary', 'digest'),
            ('client-tail', 'ordinary', 'trailing bytes'),
            ('ordinary', 'larger-response', 'encrypted response length'),
        ]:
            with self.subTest(client=client_mode, relay=relay_mode):
                self.policy.write_text(client_mode)
                with relay_fixture(relay_mode) as (relay, _, _):
                    with self.assertRaisesRegex(ValueError, reason):
                        self.observe(relay)

    def test_partial_session_timeout_reaps_child_and_closes_upstream(self):
        started = time.monotonic()
        with relay_fixture('stall') as (relay, seen, errors):
            with self.assertRaises(TimeoutError):
                self.observe(relay, 0.6)
        self.assertEqual(errors, [])
        self.assertEqual(seen, [CHALLENGE])
        self.assertLess(time.monotonic() - started, 3)
        pid = Path(str(self.policy) + '.pid').read_text()
        self.assertFalse((Path('/proc') / pid).exists())

    def test_each_frame_rejects_bad_bounds_and_truncated_body(self):
        payloads = [CHALLENGE, OFFER, FIRST, SECOND, REQUEST, RESPONSE, hashlib.sha256(RESPONSE).digest()]
        for index, (low, high) in enumerate(observation.BOUNDS):
            for size in (low - 1, high + 1, None):
                with self.subTest(phase=observation.PHASE_NAMES[index], size=size):
                    client, peer = socket.socketpair()
                    upstream, relay = socket.socketpair()
                    with client, peer, upstream, relay:
                        senders = [client, relay]
                        for i, body in enumerate(payloads[:index]):
                            senders[i % 2].sendall(packet(body))
                        malformed = packet(payloads[index])[:-1] if size is None else size.to_bytes(4, 'big')
                        senders[index % 2].sendall(malformed)
                        senders[index % 2].shutdown(socket.SHUT_WR)
                        with self.assertRaisesRegex(ValueError, 'closed before' if size is None else 'frame length'):
                            observation._forward_session(peer, upstream, time.monotonic() + 1)


if __name__ == '__main__':
    unittest.main()
