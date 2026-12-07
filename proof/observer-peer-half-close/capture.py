"""Collect fixture-owned socket returns and a terminal receive-queue sample beside the original observer."""
import array
from concurrent.futures import ThreadPoolExecutor
import fcntl
import json
import os
from pathlib import Path
import select
import socket
import struct
import termios
import threading

from peer import Peer, TIMEOUT, endpoints, identity, require, stamp, read_record


def relay_peer(listener, bodies, received):
    with listener.accept()[0] as tcp:
        peer = Peer(tcp)
        for phase, body in enumerate(bodies):
            if phase % 2 == 0:
                peer.receive(phase, body)
            else:
                peer.send(phase, body)
        result = {'calls': peer.calls, 'endpoint': endpoints(tcp), 'socket': identity(tcp)}
        received.set()
        return result


def receiver_sample(keeper, observer):
    # The source's observer FD stays open until the checked child emits stdout and exits.
    # Locate only its reverse established connection, using both addresses and inode ownership.
    local = observer._tcp_address(tuple(keeper.getpeername()))
    remote = observer._tcp_address(tuple(keeper.getsockname()))
    rows = [row.split() for row in Path('/proc/self/net/tcp').read_text().splitlines()[1:]]
    matches = [int(row[9]) for row in rows if row[1:3] == [local, remote]]
    require(len(matches) == 1, 'expected unique reverse TCP connection')
    inode = matches[0]
    for path in Path('/proc/self/fd').iterdir():
        try:
            target = os.readlink(path)
        except FileNotFoundError:
            continue
        if target == f'socket:[{inode}]':
            break
    else:
        raise ValueError('reverse TCP socket is not owned by the observer process')
    with socket.socket(fileno=os.dup(int(path.name))) as receiver:
        poll = select.poll()
        poll.register(receiver, select.POLLRDHUP)
        ready = poll.poll(TIMEOUT * 1000)
        require(len(ready) == 1 and ready[0][1] & select.POLLRDHUP, 'no peer write shutdown on observer socket')
        queued = array.array('i', [0])
        fcntl.ioctl(receiver, termios.FIONREAD, queued, True)
        return {'socket': identity(receiver), 'endpoint': endpoints(receiver), 'fionread': queued[0],
                'tcp_state': receiver.getsockopt(socket.IPPROTO_TCP, socket.TCP_INFO, 1)[0],
                'poll_events': ready[0][1], 'at': stamp()}


def serve_keeper(listener, received, observer, release):
    owned = []
    try:
        with listener.accept()[0] as control:
            control.settimeout(TIMEOUT)
            peer_pid, _, _ = struct.unpack('3i', control.getsockopt(socket.SOL_SOCKET, socket.SO_PEERCRED, 12))
            fds = array.array('i')
            data, anc, flags, _ = control.recvmsg(1, socket.CMSG_SPACE(fds.itemsize), socket.MSG_CMSG_CLOEXEC)
            for level, kind, packed in anc:
                if level == socket.SOL_SOCKET and kind == socket.SCM_RIGHTS:
                    fds.frombytes(packed)
            owned.extend(fds)
            require(data == b'F' and not flags & (socket.MSG_TRUNC | socket.MSG_CTRUNC) and len(fds) == 1, 'invalid descriptor transfer')
            hello = read_record(control)
            with socket.socket(fileno=owned.pop()) as keeper:
                require(peer_pid == hello['pid'] and os.stat(f"/proc/{peer_pid}/fd/{hello['fd']}").st_ino == hello['socket']['inode']
                        and hello['socket'] == identity(keeper) and hello['endpoint'] == endpoints(keeper),
                        'transferred socket differs from authenticated local fixture process')
                acquired = stamp()
                control.sendall(b'H')
                report = read_record(control)
                require(received.wait(TIMEOUT), 'upstream peer did not receive the full seventh frame')
                receiver = receiver_sample(keeper, observer)
                info = {'peer_pid': peer_pid, 'handoff': hello, 'acquired': acquired,
                        'socket_at_barrier': identity(keeper),
                        'sender_tcp_state': keeper.getsockopt(socket.IPPROTO_TCP, socket.TCP_INFO, 1)[0],
                        'receiver': receiver}
                control.sendall(b'S')
                require(release.wait(TIMEOUT), 'ordinary observer did not return')
                info.update(socket_after_observer_return=identity(keeper), released_after=stamp())
                return report, info
    finally:
        for fd in owned:
            os.close(fd)


def acquire(tmp, executable, bodies, observer, tcp):
    received, release = threading.Event(), threading.Event()
    # Path is in a private temporary directory, and only the new framing child receives its name.
    control_path = str(tmp / 'control.sock')
    params = tmp / 'fixture.json'
    params.write_text(json.dumps({'bodies': [b.hex() for b in bodies], 'control': control_path}))
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as server, socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as keeper:
        server.bind(('127.0.0.1', 0))
        keeper.bind(control_path)
        for listener in (server, keeper):
            listener.listen(1)
            listener.settimeout(TIMEOUT)
        relay_endpoint = list(server.getsockname())
        with ThreadPoolExecutor(max_workers=2) as pool:
            relay = pool.submit(relay_peer, server, bodies, received)
            custody = pool.submit(serve_keeper, keeper, received, observer, release)
            start = stamp()
            try:
                seen, returns = tcp.observe(executable, params, observer.PUBLIC_CASE,
                                            f'127.0.0.1:{relay_endpoint[1]}', TIMEOUT)
                stop = stamp()
            finally:
                release.set()
            client, custody_record = custody.result()
            remote = relay.result()
    for field in observer.PAYLOAD_FIELDS:
        seen[field] = seen[field].hex()
    return {'observation': seen, 'tcp_returns': returns, 'client_peer': client, 'relay_peer': remote,
            'relay_listener': relay_endpoint,
            'custody': custody_record, 'observer_bracket': [start, stop]}
