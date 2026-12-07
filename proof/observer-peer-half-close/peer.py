#!/usr/bin/env python3
"""Instrumented public framing peer for a local TCP experiment."""
import array
import ctypes
import hashlib
import json
import os
from pathlib import Path
import socket
import sys
import time

COOKIE = getattr(socket, 'SO_COOKIE', 57)  # Linux asm-generic/socket.h
TIMEOUT = 12


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def identity(s):
    return {'cookie': int.from_bytes(s.getsockopt(socket.SOL_SOCKET, COOKIE, 8), sys.byteorder),
            'inode': os.fstat(s.fileno()).st_ino}


def endpoints(s):
    return {'local': list(s.getsockname()), 'remote': list(s.getpeername())}


def stamp():
    return time.monotonic_ns()


def packet(body):
    return len(body).to_bytes(4, 'big') + body


class Peer:
    def __init__(self, sock):
        self.sock = sock
        self.calls = []
        self.sock.settimeout(TIMEOUT)

    def send(self, phase, body):
        remaining = memoryview(packet(body))
        while remaining:
            before = stamp()
            n = self.sock.send(remaining)
            after = stamp()
            require(0 < n <= len(remaining), 'fixture send made no progress')
            self.calls.append([phase, 'send', len(remaining), n, digest(remaining[:n]), before, after])
            remaining = remaining[n:]

    def read(self, phase, size):
        data = bytearray()
        while len(data) < size:
            demand = size - len(data)
            before = stamp()
            part = self.sock.recv(demand)
            after = stamp()
            require(0 < len(part) <= demand, 'fixture read closed early')
            self.calls.append([phase, 'recv', demand, len(part), digest(part), before, after])
            data.extend(part)
        return bytes(data)

    def receive(self, phase, expected):
        header = self.read(phase, 4)
        require(int.from_bytes(header, 'big') == len(expected), 'different fixture frame size')
        result = self.read(phase, len(expected))
        require(result == expected, 'different fixture frame body')
        return result


def send_record(control, record):
    body = json.dumps(record, separators=(',', ':')).encode()
    require(len(body) <= 1_000_000, 'overlarge local peer record')
    control.sendall(packet(body))


def read_record(control):
    def exact(n):
        data = bytearray()
        while len(data) < n:
            part = control.recv(n - len(data))
            require(part, 'truncated local peer record')
            data.extend(part)
        return bytes(data)
    size = int.from_bytes(exact(4), 'big')
    require(0 < size <= 1_000_000, 'overlarge local peer record')
    return json.loads(exact(size))


def client(params, address, limit):
    inputs = json.loads(Path(params).read_bytes())
    bodies = [bytes.fromhex(w) for w in inputs['bodies']]
    require(sys.stdin.buffer.read() == b'What is 2 + 2?' and limit == '8', 'different public case')
    host, port = address.split(':')
    require(host == '127.0.0.1', 'expected local observer')
    with socket.create_connection((host, int(port)), TIMEOUT) as tcp, socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as control:
        control.settimeout(TIMEOUT)
        control.connect(inputs['control'])
        hello = {'fd': tcp.fileno(), 'pid': os.getpid(), 'endpoint': endpoints(tcp), 'socket': identity(tcp)}
        fd = array.array('i', [tcp.fileno()])
        require(control.sendmsg([b'F'], [(socket.SOL_SOCKET, socket.SCM_RIGHTS, fd)]) == 1,
                'incomplete descriptor handoff')
        send_record(control, hello)
        require(control.recv(1) == b'H', 'missing custody acknowledgement')
        peer = Peer(tcp)
        for phase, body in enumerate(bodies[:6]):
            if phase % 2 == 0:
                peer.send(phase, body)
            else:
                received = peer.receive(phase, body)
        receipt = hashlib.sha256(received).digest()
        require(receipt == bodies[6], 'different fixture receipt')
        peer.send(6, receipt)
        # Record the actual Linux return value on the same descriptor that sent the receipt.
        shutdown = ctypes.CDLL(None, use_errno=True).shutdown
        shutdown.argtypes = [ctypes.c_int, ctypes.c_int]
        shutdown.restype = ctypes.c_int
        before = stamp()
        rc = shutdown(tcp.fileno(), socket.SHUT_WR)
        after = stamp()
        if rc:
            raise OSError(ctypes.get_errno(), 'fixture shutdown failed')
        report = {'calls': peer.calls, 'shutdown': {'how': socket.SHUT_WR, 'result': rc,
                  'before': before, 'after': after, 'socket': identity(tcp)}}
        send_record(control, report)
        require(control.recv(1) == b'S', 'observer receive state was not sampled')
    sys.stdout.buffer.write(b'2 + 2 = 4.')


if __name__ == '__main__':
    client(*sys.argv[1:])
