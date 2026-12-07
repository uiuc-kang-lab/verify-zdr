"""Sample the actual connected VSOCK peer of an already authorized Linux relay."""
from contextlib import contextmanager
import ctypes
from dataclasses import dataclass
import errno
import os
from pathlib import Path
import platform
import runpy
import select
import socket
import stat
import sys

TCP = runpy.run_path(str(Path(__file__).resolve().parents[1] / "padded-native-upstream-relay-custody/guard.py"))
PIDFD_GETFD = 438
SO_COOKIE = 57
GUEST_PORT = 5000
DIRECTORY = os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC
LIBC = ctypes.CDLL(None, use_errno=True)
LIBC.syscall.restype = ctypes.c_long
LIBC.getsockopt.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_void_p,
                           ctypes.POINTER(ctypes.c_uint32)]
LIBC.getsockopt.restype = ctypes.c_int


class VsockNotConnected(ValueError):
    """No owned relay VSOCK stream has reached a connected state."""


def cookie(fd):
    value = ctypes.c_uint64()
    width = ctypes.c_uint32(ctypes.sizeof(value))
    if LIBC.getsockopt(fd, socket.SOL_SOCKET, SO_COOKIE, ctypes.byref(value), ctypes.byref(width)) != 0:
        error = ctypes.get_errno()
        raise OSError(error, os.strerror(error))
    if width.value != ctypes.sizeof(value) or not value.value:
        raise ValueError("invalid kernel socket cookie")
    return value.value


class RelayDescriptors:
    """Read an owned socket table and duplicate one nominated descriptor briefly."""

    def __init__(self, pid, pidfd):
        if sys.platform != "linux" or platform.machine() not in ("x86_64", "aarch64"):
            raise ValueError("relay descriptor sampling requires supported Linux pidfds")
        if type(pid) is not int or pid <= 0 or type(pidfd) is not int or pidfd < 0:
            raise ValueError("expected the authorized relay PID and pidfd")
        self.pid = pid
        self.pidfd = self.proc = None
        try:
            self.pidfd = os.dup(pidfd)
            self.live()
            self.proc = os.open(f"/proc/{pid}", DIRECTORY | os.O_NOFOLLOW)
            self.live()
        except BaseException:
            self.close()
            raise

    def live(self):
        if self.pidfd is None:
            raise ValueError("relay descriptor custody has closed")
        watched = select.poll()
        watched.register(self.pidfd, select.POLLIN)
        if watched.poll(0):
            raise ValueError("the original relay is no longer live")
        with Path(f"/proc/self/fdinfo/{self.pidfd}").open(encoding="ascii") as info:
            pids = [line.split(":", 1)[1].strip() for line in info if line.startswith("Pid:")]
        if pids != [str(self.pid)]:
            raise ValueError("pidfd belongs to another authorized relay")

    def sockets(self):
        self.live()
        directory = os.open("fd", DIRECTORY, dir_fd=self.proc)
        sockets = {}
        try:
            for fd in os.listdir(directory):
                if not fd.isdecimal():
                    continue
                try:
                    link = os.readlink(fd, dir_fd=directory)
                except FileNotFoundError:
                    continue
                if link.startswith("socket:[") and link.endswith("]"):
                    inode = link[8:-1]
                    if not inode.isdecimal() or not int(inode):
                        raise ValueError("invalid relay socket inode")
                    sockets[int(fd)] = int(inode)
        finally:
            os.close(directory)
        self.live()
        return sockets

    @contextmanager
    def duplicate(self, fd, expected_inode):
        self.live()
        copy = LIBC.syscall(PIDFD_GETFD, self.pidfd, fd, 0)
        if copy < 0:
            error = ctypes.get_errno()
            raise OSError(error, os.strerror(error))
        try:
            info = os.fstat(copy)
            if not stat.S_ISSOCK(info.st_mode) or info.st_ino != expected_inode:
                raise ValueError("the nominated relay descriptor changed before sampling")
            with socket.socket(fileno=copy) as stream:
                copy = -1
                yield stream
        finally:
            if copy >= 0:
                os.close(copy)

    def close(self):
        for name in ("proc", "pidfd"):
            fd = getattr(self, name)
            if fd is not None:
                setattr(self, name, None)
                os.close(fd)

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc_value, traceback):
        self.close()


@dataclass(frozen=True)
class SocketSample:
    identity: tuple[int, int]
    cookie: int
    local: tuple[int, int]
    peer: tuple[int, int]


@dataclass(frozen=True)
class Binding:
    socket: SocketSample
    relay_fds: tuple[int, ...]


def endpoint(value):
    if (type(value) is not tuple or len(value) != 2
            or any(type(field) is not int or not 0 <= field < (1 << 32) for field in value)):
        raise ValueError("invalid kernel VSOCK endpoint")
    return value


def read_connected(stream):
    domain = stream.getsockopt(socket.SOL_SOCKET, socket.SO_DOMAIN)
    kind = stream.getsockopt(socket.SOL_SOCKET, socket.SO_TYPE)
    if domain != socket.AF_VSOCK or kind != socket.SOCK_STREAM:
        return None
    try:
        peer = endpoint(stream.getpeername())
    except OSError as error:
        if error.errno == errno.ENOTCONN:
            return None
        raise
    info = os.fstat(stream.fileno())
    return SocketSample((info.st_dev, info.st_ino), cookie(stream.fileno()),
                        endpoint(stream.getsockname()), peer)


def sample_peer(descriptors, expected_peer):
    sockets = descriptors.sockets()
    connected = {}
    for fd, inode in sorted(sockets.items()):
        with descriptors.duplicate(fd, inode) as stream:
            observed = read_connected(stream)
        if observed is not None:
            previous, aliases = connected.setdefault(observed.identity, (observed, []))
            if observed.identity[1] != inode or observed != previous:
                raise ValueError("aliases report different VSOCK identities or endpoints")
            aliases.append(fd)
    if sockets != descriptors.sockets():
        raise ValueError("the relay socket descriptor table changed during sampling")
    if not connected:
        raise VsockNotConnected("the relay has no connected VSOCK stream")
    if len(connected) != 1:
        raise ValueError("expected one unambiguous connected relay VSOCK stream")
    observed, aliases = next(iter(connected.values()))
    if set(aliases) != {fd for fd, inode in sockets.items() if inode == observed.identity[1]}:
        raise ValueError("an enrolled VSOCK alias has no matching connected sample")
    if observed.peer != expected_peer:
        raise ValueError("actual VSOCK peer differs from the selected launch CID and port")
    return Binding(observed, tuple(aliases))


class RelayVsockCustody:
    """Bind the same guarded TCP relay to the connected socket's actual VSOCK peer."""

    def __init__(self, stream, *, pid, pidfd, expected_start_ticks, expected_relay_sha256,
                 expected_cid, expected_port=GUEST_PORT):
        if type(expected_start_ticks) is not int or expected_start_ticks <= 0:
            raise ValueError("expected the authorized relay start tick")
        self.expected_peer = endpoint((expected_cid, expected_port))
        if not 4 <= expected_cid < (1 << 32) - 1 or not 0 < expected_port < (1 << 32) - 1:
            raise ValueError("expected the selected launch CID and VSOCK port")
        self.tcp = self.descriptors = None
        try:
            self.descriptors = RelayDescriptors(pid, pidfd)
            self.tcp = TCP["RelayCustody"](stream, pid=pid, pidfd=self.descriptors.pidfd,
                                           expected_sha256=expected_relay_sha256,
                                           expected_start_ticks=expected_start_ticks)
            self.bound = self._sample(stream)
        except BaseException:
            self.close()
            raise

    def _sample(self, stream):
        self.tcp.check(stream)
        reached = sample_peer(self.descriptors, self.expected_peer)
        self.tcp.check(stream)
        return reached

    def check(self, stream):
        if self.tcp is None:
            raise ValueError("relay VSOCK custody has closed")
        reached = self._sample(stream)
        if reached != self.bound:
            raise ValueError("the original relay VSOCK binding changed")
        return reached

    def close(self):
        if self.tcp is not None:
            self.tcp.close()
            self.tcp = None
        if self.descriptors is not None:
            self.descriptors.close()
            self.descriptors = None

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc_value, traceback):
        self.close()
