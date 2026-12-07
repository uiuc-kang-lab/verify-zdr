"""Check sampled custody of an enrolled local TCP relay leg on Linux."""
from dataclasses import dataclass
import hashlib
import os
from pathlib import Path
import re
import select
import socket
import stat
import sys

SELECTED_RELAY_SHA256 = "a203815c78d082515948ea750b3e5cef54b19452a7009407c916d8ce88e871c6"
MAX_EXECUTABLE_BYTES = 64 * 1024 * 1024
OPEN_DIRECTORY = os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC


class RelayNotAccepted(ValueError):
    """The relay has no accepted descriptor for the connected leg at this sample."""


def identity(info):
    return info.st_dev, info.st_ino


def executable_state(info):
    return (*identity(info), info.st_size, info.st_mtime_ns, info.st_ctime_ns)


def tcp_address(endpoint):
    host, port = endpoint
    word = int.from_bytes(socket.inet_aton(host), sys.byteorder)
    return f"{word:08X}:{port:04X}"


@dataclass(frozen=True)
class Binding:
    local_fd: int
    local_identity: tuple[int, int]
    local_address: tuple[str, int]
    relay_address: tuple[str, int]
    relay_inode: int
    relay_fds: tuple[int, ...]


class RelayCustody:
    """Hold the authorized lifetime and pin the connected TCP peer at each check.

    The trusted caller supplies a pidfd obtained from the original authorized
    relay launch, its PID, and the expected executable digest. It retains socket
    ownership and uses the same connected leg. The samples cover the TCP peer
    and relay executable. VSOCK, exclusive topology and effects between checks
    need separate evidence.
    """

    def __init__(self, stream, *, pid, pidfd, expected_sha256=SELECTED_RELAY_SHA256, expected_start_ticks=None):
        if sys.platform != "linux":
            raise ValueError("relay custody requires Linux procfs and pidfds")
        if type(pid) is not int or pid <= 0 or type(pidfd) is not int or pidfd < 0:
            raise ValueError("expected the authorized relay PID and pidfd")
        if type(expected_sha256) is not str or re.fullmatch(r"[0-9a-f]{64}", expected_sha256) is None:
            raise ValueError("expected a pinned relay executable SHA-256")
        if expected_start_ticks is not None and (type(expected_start_ticks) is not int or expected_start_ticks <= 0):
            raise ValueError("expected the authorized relay start tick")
        self._pid = pid
        self._pidfd = self._proc = self._exe = None
        try:
            self._pidfd = os.dup(pidfd)
            self._live()
            self._proc = os.open(f"/proc/{pid}", OPEN_DIRECTORY | os.O_NOFOLLOW)
            self.start_ticks = self._start_ticks()
            if expected_start_ticks is not None and self.start_ticks != expected_start_ticks:
                raise ValueError("relay belongs to another authorized lifetime")
            self._exe = os.open("exe", os.O_RDONLY | os.O_CLOEXEC, dir_fd=self._proc)
            info = os.fstat(self._exe)
            if not stat.S_ISREG(info.st_mode) or not 0 < info.st_size <= MAX_EXECUTABLE_BYTES:
                raise ValueError("expected a bounded relay executable")
            self._executable = executable_state(info)
            with os.fdopen(os.dup(self._exe), "rb") as image:
                data = image.read(info.st_size + 1)
            if len(data) != info.st_size or hashlib.sha256(data).hexdigest() != expected_sha256:
                raise ValueError("relay executable differs from the authorized pin")
            self._bound = self._sample(stream)
        except BaseException:
            self.close()
            raise

    def _live(self):
        if self._pidfd is None:
            raise ValueError("relay custody has closed")
        wait = select.poll()
        wait.register(self._pidfd, select.POLLIN)
        # Any pidfd poll event loses the live binding, including invalidation.
        if wait.poll(0):
            raise ValueError("the original relay is no longer live")
        with Path(f"/proc/self/fdinfo/{self._pidfd}").open(encoding="ascii") as info:
            pids = [line.split(":", 1)[1].strip() for line in info if line.startswith("Pid:")]
        if pids != [str(self._pid)]:
            raise ValueError("pidfd belongs to another process")

    def _check_executable(self):
        if (executable_state(os.fstat(self._exe)) != self._executable
                or executable_state(os.stat("exe", dir_fd=self._proc)) != self._executable):
            raise ValueError("the original relay executable changed")

    def _start_ticks(self):
        fd = os.open("stat", os.O_RDONLY | os.O_CLOEXEC, dir_fd=self._proc)
        with os.fdopen(fd, encoding="ascii") as record:
            _, separator, fields = record.read().rpartition(") ")
        tail = fields.split()
        if not separator or len(tail) <= 19 or not tail[19].isdecimal() or int(tail[19]) <= 0:
            raise ValueError("invalid relay process start tick")
        return int(tail[19])

    def _peer(self, local, remote):
        inverse = [tcp_address(remote), tcp_address(local), "01"]
        fd = os.open("net/tcp", os.O_RDONLY | os.O_CLOEXEC, dir_fd=self._proc)
        with os.fdopen(fd, encoding="ascii") as table:
            inodes = [columns[9] for line in table if len(columns := line.split()) > 9
                      and columns[1:4] == inverse]
        if not inodes or inodes == ["0"]:
            raise RelayNotAccepted("the relay has not accepted the connected TCP peer")
        if len(inodes) != 1 or not inodes[0].isdecimal():
            raise ValueError("cannot identify one established relay-side TCP socket")
        inode = int(inodes[0])
        fds = os.open("fd", OPEN_DIRECTORY, dir_fd=self._proc)
        owners = []
        try:
            for entry in os.listdir(fds):
                if not entry.isdecimal():
                    continue
                try:
                    link = os.readlink(entry, dir_fd=fds)
                except FileNotFoundError:
                    continue
                if link == f"socket:[{inode}]":
                    owners.append(int(entry))
        finally:
            os.close(fds)
        if not owners:
            raise RelayNotAccepted("the authorized relay does not own the connected TCP peer")
        return inode, tuple(sorted(owners))

    def _sample(self, stream):
        self._live()
        self._check_executable()
        if stream.family != socket.AF_INET or stream.type != socket.SOCK_STREAM:
            raise ValueError("expected the enrolled IPv4 TCP leg")
        fd = stream.fileno()
        info = os.fstat(fd)
        if not stat.S_ISSOCK(info.st_mode):
            raise ValueError("the enrolled descriptor is no longer a socket")
        local, remote = stream.getsockname(), stream.getpeername()
        if local[0] != "127.0.0.1" or remote[0] != "127.0.0.1":
            raise ValueError("both enrolled endpoints must use IPv4 loopback")
        inode, owners = self._peer(local, remote)
        if stream.fileno() != fd or identity(os.fstat(fd)) != identity(info):
            raise ValueError("the enrolled local descriptor changed during the check")
        self._check_executable()
        if self._start_ticks() != self.start_ticks:
            raise ValueError("the original relay process start tick changed")
        self._live()
        return Binding(fd, identity(info), local, remote, inode, owners)

    def check(self, stream):
        """Return the original binding when this sample agrees with enrollment."""
        reached = self._sample(stream)
        if reached != self._bound:
            raise ValueError("the original TCP relay binding changed")
        return reached

    def close(self):
        for name in ("_exe", "_proc", "_pidfd"):
            fd = getattr(self, name)
            if fd is not None:
                setattr(self, name, None)
                os.close(fd)

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc_value, traceback):
        self.close()
