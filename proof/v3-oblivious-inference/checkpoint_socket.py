"""Carry one already immutable checkpoint fd into the local capture container."""
from contextlib import contextmanager, ExitStack
import os
from pathlib import Path
import select
import socket
import stat
import struct
import threading

from immutable_checkpoint import require_immutable


FD = struct.Struct('i')


@contextmanager
def offer_checkpoint(source, directory):
    """Serve a read-only descriptor on a private, one-use Unix socket."""
    path = directory / 'checkpoint.sock'
    with ExitStack() as stack:
        directory.mkdir(mode=0o700)
        stack.callback(directory.rmdir)
        fd = os.open(source, os.O_RDONLY | os.O_CLOEXEC | os.O_NONBLOCK | os.O_NOCTTY)
        stack.callback(os.close, fd)
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise ValueError("checkpoint handoff requires a regular file")
        require_immutable(fd)
        listener = stack.enter_context(socket.socket(socket.AF_UNIX, socket.SOCK_SEQPACKET))
        listener.bind(str(path))
        stack.callback(path.unlink)
        listener.listen(1)
        cancel, watch = socket.socketpair()
        stack.enter_context(cancel)
        stack.enter_context(watch)
        delivered = threading.Event()
        failures = []

        def serve():
            try:
                poll = select.poll()
                poll.register(watch, select.POLLIN)
                poll.register(listener, select.POLLIN)
                ready = dict(poll.poll())
                if watch.fileno() in ready:
                    return
                with listener.accept()[0] as peer:
                    listener.close()
                    if peer.sendmsg([b'M'], [(socket.SOL_SOCKET, socket.SCM_RIGHTS, FD.pack(fd))]) != 1:
                        raise OSError("short checkpoint descriptor send")
                    delivered.set()
            except Exception as exc:
                failures.append(exc)

        server = threading.Thread(target=serve)
        server.start()
        try:
            yield path
        finally:
            cancel.sendall(b'x')
            server.join()
        if failures:
            raise failures[0]
        if not delivered.is_set():
            raise ValueError("capture completed without receiving the checkpoint descriptor")


@contextmanager
def received_checkpoint(path):
    """Keep the received fd local through preparation, including its child exec."""
    with socket.socket(socket.AF_UNIX, socket.SOCK_SEQPACKET) as client:
        client.connect(str(path))
        data, controls, flags, _ = client.recvmsg(2, socket.CMSG_SPACE(2 * FD.size), socket.MSG_CMSG_CLOEXEC)
    with ExitStack() as stack:
        fds = []
        for level, kind, raw in controls:
            if (level, kind) == (socket.SOL_SOCKET, socket.SCM_RIGHTS):
                for fd, in FD.iter_unpack(raw):
                    stack.callback(os.close, fd)
                    fds.append(fd)
        if (data != b'M' or flags & (socket.MSG_TRUNC | socket.MSG_CTRUNC)
                or len(controls) != 1 or len(fds) != 1):
            raise ValueError("invalid immutable checkpoint descriptor transfer")
        yield Path(f'/proc/self/fd/{fds[0]}')
