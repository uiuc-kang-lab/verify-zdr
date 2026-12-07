"""Observe the validated client's one public reference session on a trusted Linux host.

Callers supply private executable and policy snapshots already checked against the
signed release. No arbitrary input or command line is accepted from the relay.
"""
import hashlib
import json
import math
import os
from pathlib import Path
import select
import socket
import subprocess
import sys
import time
from types import MappingProxyType

PUBLIC_CASE = MappingProxyType({
    'prompt': 'What is 2 + 2?', 'token_limit': 8, 'completed_response': '2 + 2 = 4.',
})
PHASE_NAMES = ('challenge', 'offer', 'first', 'second', 'request', 'response', 'receipt')
PAYLOAD_FIELDS = ('challenge', 'offer', 'first_flight', 'second_flight',
                  'request_ciphertext', 'response_ciphertext', 'receipt')
# Four-byte big-endian headers are excluded. The request has an eight-byte ZNR1
# prefix plus the channel's 25 bytes. The service caps its NSM document at 12,262.
BOUNDS = ((32, 32), (177, 176 + 12_262), (48, 48), (48, 48),
          (47, 47), (26, 61_440 + 26), (32, 32))


def _unix_second():
    # Match the client's SystemTime::duration_since(UNIX_EPOCH).as_secs()
    # without rounding a fractional second through a floating-point value.
    return time.time_ns() // 1_000_000_000


def _remaining(deadline):
    left = deadline - time.monotonic()
    if left <= 0:
        raise TimeoutError('public client session deadline expired')
    return left


def _connect_relay(address, deadline):
    # getaddrinfo itself has no timeout. Isolate the system resolver so a hung
    # DNS lookup can be killed and reaped within the same session deadline.
    resolver = (
        'import json, socket, sys\n'
        'print(json.dumps(socket.getaddrinfo(sys.argv[1], int(sys.argv[2]), '
        'type=socket.SOCK_STREAM, proto=socket.IPPROTO_TCP)))'
    )
    try:
        rows = subprocess.run([sys.executable, '-I', '-S', '-c', resolver, address[0], str(address[1])],
                              stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                              timeout=_remaining(deadline), check=True)
    except subprocess.TimeoutExpired as error:
        raise TimeoutError('public relay name resolution timed out') from error
    except subprocess.CalledProcessError as error:
        raise OSError('public relay name resolution failed') from error
    last_error = None
    for family, kind, protocol, _, sockaddr in json.loads(rows.stdout):
        stream = socket.socket(family, kind, protocol)
        try:
            stream.settimeout(_remaining(deadline))
            stream.connect(tuple(sockaddr))
            return stream
        except OSError as error:
            stream.close()
            last_error = error
    raise OSError('could not reach the selected public relay') from last_error


def _tcp_address(endpoint):
    host, port = endpoint
    ipv4 = int.from_bytes(socket.inet_aton(host), sys.byteorder)
    return f'{ipv4:08X}:{port:04X}'


def _require_child_peer(peer, child):
    # /proc/PID/net/tcp is namespace-wide. Match both loopback endpoints in
    # the *client* direction, then require the matching established inode on
    # that child's own open descriptors before opening the selected relay.
    local = _tcp_address(peer.getpeername())
    remote = _tcp_address(peer.getsockname())
    proc = Path('/proc') / str(child.pid)
    with (proc / 'net/tcp').open() as table:
        inodes = {row[9] for line in table if (row := line.split())[1:4] == [local, remote, '01']}
    if len(inodes) == 1 and '0' not in inodes:
        target = 'socket:[' + inodes.pop() + ']'
        for fd in (proc / 'fd').iterdir():
            try:
                if os.readlink(fd) == target and child.poll() is None:
                    return
            except FileNotFoundError:  # fd closed between enumeration and readlink
                continue
    raise ValueError('loopback peer is not the selected client process')


def _accept_child(listener, child, deadline):
    while child.poll() is None:
        listener.settimeout(min(_remaining(deadline), 0.1))
        try:
            peer, _ = listener.accept()
        except TimeoutError:
            continue
        try:
            _require_child_peer(peer, child)
        except BaseException:
            peer.close()
            raise
        return peer
    raise ValueError('selected client exited before connecting')


def _read_exact(stream, n, deadline):
    data = bytearray()
    while len(data) < n:
        stream.settimeout(_remaining(deadline))
        part = stream.recv(n - len(data))
        if not part:
            raise ValueError('connection closed before completing the public client session')
        data.extend(part)
    return bytes(data)


def _expect_eof(stream, deadline):
    stream.settimeout(_remaining(deadline))
    if stream.recv(1):
        raise ValueError('unexpected trailing bytes after the public client session')


def _forward_session(peer, relay, deadline):
    phases = []
    retained = {}
    for index, (name, (low, high)) in enumerate(zip(PHASE_NAMES, BOUNDS, strict=True)):
        source, dest = (peer, relay) if index % 2 == 0 else (relay, peer)
        header = _read_exact(source, 4, deadline)
        size = int.from_bytes(header, 'big')
        if not low <= size <= high:
            raise ValueError(f'invalid {name} frame length')
        body = _read_exact(source, size, deadline)
        if name == 'receipt' and body != hashlib.sha256(retained['response_ciphertext']).digest():
            raise ValueError('delivery receipt differs from the observed encrypted response digest')
        dest.settimeout(_remaining(deadline))
        if name == 'offer':
            retained['offer_ready_at'] = _unix_second()
        dest.sendall(header + body)
        phases.append({'name': name, 'length': size, 'at': _unix_second()})
        retained[PAYLOAD_FIELDS[index]] = body
    return retained, phases


def _checked_answer(child, deadline):
    expected = PUBLIC_CASE['completed_response'].encode()
    answer = bytearray()
    while len(answer) <= len(expected):
        if not select.select([child.stdout], [], [], _remaining(deadline))[0]:
            raise TimeoutError('public client output timed out')
        part = os.read(child.stdout.fileno(), len(expected) + 1 - len(answer))
        if not part:
            break
        answer.extend(part)
    if answer != expected:
        raise ValueError('selected client output differs from the public reference answer')
    try:
        status = child.wait(timeout=_remaining(deadline))
    except subprocess.TimeoutExpired as error:
        raise TimeoutError('public client exit timed out') from error
    if status != 0:
        raise ValueError(f'selected client failed (exit {status})')
    return answer.decode('ascii')


def observe(client, policy, case, relay, timeout):
    """Return the public bytes, frame lengths/times and checked fixed answer for one session."""
    from qualify_offer import endpoint

    if case != PUBLIC_CASE or type(case['token_limit']) is not int:
        raise ValueError('only the selected public reference case may be observed')
    if not math.isfinite(timeout) or timeout <= 0:
        raise ValueError('session timeout must be positive and finite')
    address = endpoint(relay)
    deadline = time.monotonic() + timeout
    started = _unix_second()
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as listener:
        listener.bind(('127.0.0.1', 0))
        listener.listen(1)
        loopback = f'127.0.0.1:{listener.getsockname()[1]}'
        child = subprocess.Popen([Path(client).resolve(strict=True), Path(policy).resolve(strict=True),
                                  loopback, str(PUBLIC_CASE['token_limit'])], stdin=subprocess.PIPE,
                                 stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        try:
            with child.stdin:
                child.stdin.write(PUBLIC_CASE['prompt'].encode('ascii'))
            with _accept_child(listener, child, deadline) as peer:
                listener.close()
                with _connect_relay(address, deadline) as upstream:
                    retained, phases = _forward_session(peer, upstream, deadline)
                    answer = _checked_answer(child, deadline)
                    _expect_eof(peer, deadline)
        finally:
            if child.poll() is None:
                child.kill()
            child.wait()
            child.stdin.close()
            child.stdout.close()
    if len(retained['response_ciphertext']) != 26 + len(answer.encode('ascii')):
        raise ValueError('encrypted response length differs from the public reference answer')
    finished = _unix_second()
    times = [started, *(p['at'] for p in phases), finished]
    if (started < 0 or times != sorted(times)
            or not phases[0]['at'] <= retained['offer_ready_at'] <= phases[1]['at']):
        raise ValueError('trusted session clock moved backwards')
    return {**retained, 'phases': phases, 'answer': answer, 'started_at': started, 'finished_at': finished}
