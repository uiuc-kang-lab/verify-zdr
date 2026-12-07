"""Observe or replay one public reference request with the revised development client on loopback."""
import argparse
import hashlib
import json
from pathlib import Path
import shlex
import shutil
import socket
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tee/release'))
import observe_client_session as observer
import observer_tcp_returns as tcp
import qualify_client_session as sessions
import qualify_offer as offers

CLIENT = 'bd93ed4e2708748e61ffcb55ec767df8a203c7a731226e7c3b6e0ca2abd061fa'
VERIFIER = 'ac7b87bed2b7698737201bfbe2c34093078d10c29e33d6a228655c8365b4be74'
POLICY = '0fe6cb06f896db0d5b5dffd2251670ac627006dea8caec03a499c8eceb02b609'
FORMAT = 'fv-zdr-local-arm64-receipt-v1'
INBOUND = ('offer', 'second', 'response')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pin(path, expected):
    if sha(path.read_bytes()) != expected:
        raise ValueError('different development artifact: ' + path.name)


def executable(binary, emulator, directory):
    if emulator is None:
        return binary.resolve()
    runner = shutil.which(emulator)
    if not runner:
        raise ValueError('emulator unavailable')
    wrapper = directory / binary.name
    wrapper.write_text('#!/bin/sh\nexec ' + shlex.join([runner, str(binary.resolve())]) + ' "$@"\n')
    wrapper.chmod(0o700)
    return wrapper


class ClientPeer(tcp.ObservedSocket):
    def __init__(self, stream, child, log, deadline):
        super().__init__(stream, tcp.CLIENT, log, deadline)
        self.child = child
        self.checked = []

    def sendall(self, data):
        # While the response is still in our custody the client cannot finish
        # the request and close its socket before this ownership observation.
        observer._require_child_peer(self.stream, self.child)
        self.checked.append(INBOUND[len(self.checked)])
        super().sendall(data)


def capture(client, policy, port):
    deadline = time.monotonic() + 240
    log = tcp.Log()
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as listener:
        listener.bind(('127.0.0.1', 0))
        listener.listen(1)
        address = f'127.0.0.1:{listener.getsockname()[1]}'
        child = subprocess.Popen([client, policy, address, str(observer.PUBLIC_CASE['token_limit'])],
                                 stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        try:
            with child.stdin:
                child.stdin.write(observer.PUBLIC_CASE['prompt'].encode())
            with observer._accept_child(listener, child, deadline) as peer:
                listener.close()
                with socket.create_connection(('127.0.0.1', port), observer._remaining(deadline)) as upstream:
                    local = ClientPeer(peer, child, log, deadline)
                    remote = tcp.ObservedSocket(upstream, tcp.RELAY, log, deadline)
                    retained, phases = observer._forward_session(local, remote, deadline)
                    answer = observer._checked_answer(child, deadline)
                    observer._expect_eof(local, deadline)
        finally:
            if child.poll() is None:
                child.kill()
            child.wait()
            child.stdin.close()
            child.stdout.close()
    return {'format': FORMAT, 'collector_sha256': sha(Path(__file__).read_bytes()),
            'child_ownership_before_forwarding': local.checked,
            'payloads': {k: retained[k].hex() for k in observer.PAYLOAD_FIELDS},
            'offer_ready_at': retained['offer_ready_at'], 'phases': phases, 'answer': answer,
            'tcp': log.archive()}


def replay(archive, verifier, policy):
    data = json.loads(archive)
    if (data['format'] != FORMAT or data['collector_sha256'] != sha(Path(__file__).read_bytes())
            or data['child_ownership_before_forwarding'] != list(INBOUND)):
        raise ValueError('different development capture')
    phases = data['phases']
    names = [row['name'] for row in phases]
    lengths = [row['length'] for row in phases]
    times = [sessions.second(row['at']) for row in phases]
    if names != list(observer.PHASE_NAMES) or times != sorted(times):
        raise ValueError('different frame order or capture clock')
    answer = data['answer']
    if answer != observer.PUBLIC_CASE['completed_response'] or lengths[1] > offers.OFFER_LIMIT:
        raise ValueError('different public case or oversized offer')
    sessions.check_lengths(lengths, len(observer.PUBLIC_CASE['prompt'].encode()), len(answer.encode()))
    payload = {key: sessions.octets(data['payloads'][key], size, key)
               for key, size in zip(observer.PAYLOAD_FIELDS, lengths, strict=True)}
    if payload['receipt'] != hashlib.sha256(payload['response_ciphertext']).digest():
        raise ValueError('receipt does not match this response ciphertext')
    frames = [{'phase': name, 'direction': direction,
               'wire_hex': (len(body).to_bytes(4, 'big') + body).hex()}
              for name, direction, body in zip(names, sessions.DIRECTIONS, payload.values(), strict=True)]
    checked = tcp.replay(data['tcp'], frames)
    low, high = sessions.second(data['offer_ready_at']), times[2]
    if not times[0] <= low <= times[1] <= high or high - low > 330:
        raise ValueError('invalid offer validation interval')
    for sample in range(low, high + 1):
        offers.verify_public_offer(verifier, policy, POLICY, payload['challenge'], sample, payload['offer'])
    sources = [Path(__file__), Path(observer.__file__), Path(tcp.__file__), Path(offers.__file__),
               Path(sessions.__file__), ROOT / 'proof/client-session-frames/session_frames.py']
    return {'format': FORMAT, 'archive_sha256': sha(archive), 'client_sha256': CLIENT, 'verifier_sha256': VERIFIER,
            'policy_sha256': POLICY, 'public_prompt': observer.PUBLIC_CASE['prompt'], 'token_limit': observer.PUBLIC_CASE['token_limit'],
            'answer': answer,
            'child_ownership_before_forwarding': list(INBOUND), 'phase_lengths': dict(zip(names, lengths)),
            'payload_sha256': {k: sha(v) for k, v in payload.items()}, 'receipt_hex': payload['receipt'].hex(),
            'offer_validation_window': [low, high], 'observer_socket_returns': checked['total_calls'],
            'calls_and_public_bytes_sha256': data['tcp']['calls_and_public_bytes_sha256'],
            'source_sha256': {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in sources}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--verifier', type=Path, required=True)
    parser.add_argument('--policy', type=Path, required=True)
    parser.add_argument('--client', type=Path, help='collect a fresh local session using this binary')
    parser.add_argument('--relay-port', type=int)
    parser.add_argument('--emulator', help='user-mode ARM64 emulator on a development host')
    args = parser.parse_args()
    if bool(args.client) != (args.relay_port is not None):
        parser.error('capture requires both --client and --relay-port')
    pin(args.policy, POLICY)
    pin(args.verifier, VERIFIER)
    with tempfile.TemporaryDirectory() as tmp:
        if args.client:
            pin(args.client, CLIENT)
            actual = executable(args.client, args.emulator, Path(tmp))
            raw = capture(actual, args.policy, args.relay_port)
            offers.publish_new(args.archive, (json.dumps(raw, sort_keys=True) + '\n').encode())
        verifier = executable(args.verifier, args.emulator, Path(tmp))
        result = replay(offers.read_bounded(args.archive, 2_000_000), verifier, args.policy)
    print(json.dumps(result, indent=2, sort_keys=True))
