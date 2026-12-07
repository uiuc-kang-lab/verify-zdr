"""Returned socket calls of the trusted forwarding process for the fixed public case."""
import hashlib
import math
from pathlib import Path
import socket
import struct
import subprocess
import time

import observe_client_session as observer
from qualify_offer import endpoint

CLIENT = 'client_loopback'
RELAY = 'upstream_relay'
# Every successful call before the final recv(1) transfers at least one byte.
# There is one receiving and one sending pass over each completed wire frame.
MAX_WIRE_BYTES = sum(4 + high for _, high in (*observer.BOUNDS[:5],
                     (26, 26 + len(observer.PUBLIC_CASE['completed_response'].encode())), observer.BOUNDS[6]))
MAX_CALLS = 2 * MAX_WIRE_BYTES + 1
DOMAIN = b'fv-zdr/trusted-observer-tcp-return/v1\0'
TAGS = {(CLIENT, 'recv'): 0, (CLIENT, 'send'): 1, (RELAY, 'recv'): 2, (RELAY, 'send'): 3}


def add_bytes(digest, leg, method, demand, part, before_ns, after_ns):
    digest.update(struct.pack('>BIIQQ', TAGS[leg, method], demand, len(part), before_ns, after_ns))
    digest.update(part)


class Log:
    def __init__(self):
        self.origin_ns = time.monotonic_ns()
        self.rows = []
        self.digest = hashlib.sha256(DOMAIN)

    def elapsed_ns(self):
        return time.monotonic_ns() - self.origin_ns

    def returned(self, leg, method, demand, part, before_ns, after_ns):
        if len(self.rows) >= MAX_CALLS or not 0 <= len(part) <= demand:
            raise ValueError('invalid or excessive observer socket returns')
        self.rows.append([leg, method, demand, len(part), before_ns, after_ns])
        add_bytes(self.digest, leg, method, demand, part, before_ns, after_ns)

    def archive(self):
        return {'calls': self.rows, 'calls_and_public_bytes_sha256': self.digest.hexdigest()}


class ObservedSocket:
    def __init__(self, stream, leg, log, deadline):
        self.stream = stream
        self.leg = leg
        self.log = log
        self.deadline = deadline

    def settimeout(self, seconds):
        self.stream.settimeout(seconds)

    def recv(self, demand):
        before = self.log.elapsed_ns()
        part = self.stream.recv(demand)
        after = self.log.elapsed_ns()
        self.log.returned(self.leg, 'recv', demand, part, before, after)
        return part

    def sendall(self, data):
        # The forwarding loop wants all bytes. Make each local send return
        # explicit without treating that return as delivery to a peer.
        remaining = memoryview(data)
        while remaining:
            self.stream.settimeout(observer._remaining(self.deadline))
            before = self.log.elapsed_ns()
            accepted = self.stream.send(remaining)
            after = self.log.elapsed_ns()
            if not 0 < accepted <= len(remaining):
                raise ValueError('observer TCP send made no valid progress')
            self.log.returned(self.leg, 'send', len(remaining), remaining[:accepted], before, after)
            remaining = remaining[accepted:]


def observe(client, policy, case, relay, timeout):
    """Launch the checked client and use the ordinary frame copier with two watched sockets."""
    if case != observer.PUBLIC_CASE or type(case['token_limit']) is not int:
        raise ValueError('expected the fixed public reference case')
    if not math.isfinite(timeout) or timeout <= 0:
        raise ValueError('expected a positive finite deadline')
    address = endpoint(relay)
    started = observer._unix_second()
    deadline = time.monotonic() + timeout
    log = Log()
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as listener:
        listener.bind(('127.0.0.1', 0))
        listener.listen(1)
        child = subprocess.Popen([Path(client).resolve(strict=True), Path(policy).resolve(strict=True),
                                  f'127.0.0.1:{listener.getsockname()[1]}', str(case['token_limit'])],
                                 stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        try:
            with child.stdin:
                child.stdin.write(case['prompt'].encode('ascii'))
            with observer._accept_child(listener, child, deadline) as peer:
                listener.close()
                with observer._connect_relay(address, deadline) as upstream:
                    local = ObservedSocket(peer, CLIENT, log, deadline)
                    remote = ObservedSocket(upstream, RELAY, log, deadline)
                    retained, phases = observer._forward_session(local, remote, deadline)
                    answer = observer._checked_answer(child, deadline)
                    observer._expect_eof(local, deadline)
        finally:
            if child.poll() is None:
                child.kill()
            child.wait()
            child.stdin.close()
            child.stdout.close()
    # The ordinary session validator also checks the exact phase lengths and clock order.
    return ({**retained, 'phases': phases, 'answer': answer, 'started_at': started,
             'finished_at': observer._unix_second()}, log.archive())


def replay(trace, frames):
    """Check each API demand and commit its exact returned or consumed wire slice in order."""
    if (type(trace) is not dict or set(trace) != {'calls', 'calls_and_public_bytes_sha256'}
            or type(trace['calls']) is not list or not 1 <= len(trace['calls']) <= MAX_CALLS
            or frames is None or len(frames) != 7):
        raise ValueError('incomplete observer TCP return trace')
    events = iter(trace['calls'])
    digest = hashlib.sha256(DOMAIN)

    intervals = []

    def take(leg, method, remaining, eof=False):
        row = next(events, None)
        demand = 1 if eof else len(remaining)
        if (type(row) is not list or len(row) != 6 or row[:2] != [leg, method] or
                type(row[2]) is not int or row[2] != demand or type(row[3]) is not int):
            raise ValueError('different observer leg, socket call or demand')
        n = row[3]
        if (eof and n != 0) or (not eof and not 0 < n <= demand):
            raise ValueError('invalid observer socket return count')
        before, after = row[4:]
        earliest = intervals[-1][1] if intervals else 0
        if type(before) is not int or type(after) is not int or not earliest <= before <= after < 2**64:
            raise ValueError('invalid observer monotonic call brackets')
        intervals.append([before, after])
        add_bytes(digest, leg, method, demand, remaining[:n], before, after)
        return n

    def transfer(leg, method, wire):
        remaining = memoryview(wire)
        counts = []
        while remaining:
            n = take(leg, method, remaining)
            counts.append(n)
            remaining = remaining[n:]
        return counts

    phases = []
    for index, frame in enumerate(frames):
        src, dst = (CLIENT, RELAY) if index % 2 == 0 else (RELAY, CLIENT)
        direction = 'client-to-service' if src == CLIENT else 'service-to-client'
        if frame['phase'] != observer.PHASE_NAMES[index] or frame['direction'] != direction:
            raise ValueError('different protocol phase or direction')
        wire = bytes.fromhex(frame['wire_hex'])
        if len(wire) < 4 or int.from_bytes(wire[:4], 'big') != len(wire) - 4:
            raise ValueError('different frame header and size')
        header = transfer(src, 'recv', wire[:4])
        body = transfer(src, 'recv', wire[4:])
        sent = transfer(dst, 'send', wire)
        phases.append({'phase': frame['phase'], 'direction': frame['direction'], 'receive_socket': src,
                       'header_recv_returns': header, 'payload_recv_returns': body,
                       'send_socket': dst, 'frame_send_returns': sent})
    take(CLIENT, 'recv', b'', eof=True)
    end = object()
    if next(events, end) is not end or trace['calls_and_public_bytes_sha256'] != digest.hexdigest():
        raise ValueError('trailing observer call or different socket-call byte commitment')
    return {'actor': 'trusted_client_host_observer', 'phases': phases, 'total_calls': len(trace['calls']),
            'observer_monotonic_brackets_ns': intervals,
            'last_call': {'socket': CLIENT, 'method': 'recv', 'demand': 1, 'returned': 0},
            'calls_and_public_bytes_sha256': digest.hexdigest()}
