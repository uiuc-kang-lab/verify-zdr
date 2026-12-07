#!/usr/bin/env python3
"""Local framing peers for public reference offers. All post-offer frames are synthetic."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from hashlib import sha256
import json
from pathlib import Path
import socket
import sys

FIRST, SECOND, REQUEST, RESPONSE = (b'1' * 48, b'2' * 48, b'q' * 47, b'a' * 36)


def expect(condition, message):
    if not condition:
        raise ValueError(message)


def packet(body):
    return len(body).to_bytes(4, 'big') + body


def exact(sock, n):
    data = bytearray()
    while len(data) < n:
        part = sock.recv(n - len(data))
        if not part:
            raise EOFError('fixture frame truncated')
        data.extend(part)
    return bytes(data)


def receive(sock):
    size = int.from_bytes(exact(sock, 4), 'big')
    expect(size <= 12_438, 'oversize fixture frame')
    return exact(sock, size)


def serve(listener, challenge, signed):
    with listener.accept()[0] as stream:
        stream.settimeout(10)
        for outgoing, incoming in [(challenge, signed), (FIRST, SECOND), (REQUEST, RESPONSE)]:
            expect(receive(stream) == outgoing, 'fixture received unexpected request')
            stream.sendall(packet(incoming))
        expect(receive(stream) == sha256(RESPONSE).digest(), 'fixture received unexpected receipt')


@contextmanager
def relay(challenge, offer):
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as listener:
        listener.bind(('127.0.0.1', 0))
        listener.listen(1)
        listener.settimeout(10)
        with ThreadPoolExecutor(max_workers=1) as worker:
            run = worker.submit(serve, listener, challenge, offer)
            yield f'127.0.0.1:{listener.getsockname()[1]}'
            run.result()


def client(fixture, address, limit):
    # A framing test child receives the generated public challenge and expected offer digest.
    data = json.loads(Path(fixture).read_bytes())
    expect(sys.stdin.buffer.read() == b'What is 2 + 2?' and limit == '8', 'different public case')
    host, port = address.split(':')
    expect(host == '127.0.0.1', 'expected a local observer')
    with socket.create_connection((host, int(port)), 10) as stream:
        stream.sendall(packet(bytes.fromhex(data['challenge'])))
        expect(sha256(receive(stream)).hexdigest() == data['offer_sha256'], 'different relayed offer')
        stream.sendall(packet(FIRST))
        expect(receive(stream) == SECOND, 'different second flight')
        stream.sendall(packet(REQUEST))
        response = receive(stream)
        expect(response == RESPONSE, 'different response')
        stream.sendall(packet(sha256(response).digest()))
    sys.stdout.buffer.write(b'2 + 2 = 4.')


if __name__ == '__main__':
    client(*sys.argv[1:])
