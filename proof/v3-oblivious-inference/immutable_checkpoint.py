"""Authenticate an already immutable Linux checkpoint and retain its descriptor."""
from contextlib import contextmanager
import ctypes
import errno
import fcntl
import hashlib
import os
import stat
import struct


# Linux x86-64 and aarch64, _IOWR('f', 134, struct fsverity_digest).
MEASURE_VERITY = 0xc0046686
CONTENT_SEALS = fcntl.F_SEAL_WRITE | fcntl.F_SEAL_GROW | fcntl.F_SEAL_SHRINK


def filesystem_type(fd):
    # On both supported LP64 Linux ABIs struct statfs contains 15 native
    # words. The first is f_type. Query the file itself even when it came
    # from a mount in another namespace via SCM_RIGHTS.
    if os.uname().machine not in ('x86_64', 'aarch64') or ctypes.sizeof(ctypes.c_long) != 8:
        raise ValueError("unsupported fs-verity statfs ABI")
    libc = ctypes.CDLL(None, use_errno=True)
    statfs = (ctypes.c_long * 15)()
    if libc.fstatfs(fd, ctypes.byref(statfs)) != 0:
        code = ctypes.get_errno()
        raise OSError(code, os.strerror(code))
    return statfs[0]


def require_immutable(fd):
    try:
        seals = fcntl.fcntl(fd, fcntl.F_GET_SEALS)
    except OSError as exc:
        if exc.errno not in (errno.EINVAL, errno.ENOTTY, errno.EOPNOTSUPP):
            raise
    else:
        if seals & CONTENT_SEALS != CONTENT_SEALS:
            raise ValueError("checkpoint lacks write, grow or shrink protection")
        return

    # A userspace filesystem could synthesize an ioctl response. Limit this
    # mode to kernel filesystems with the fs-verity implementation.
    # ext4, btrfs and f2fs filesystem magic values from linux/magic.h.
    if filesystem_type(fd) not in (0xef53, 0x9123683e, 0xf2f52010):
        raise ValueError("checkpoint requires content seals or an fs-verity inode")
    measurement = bytearray(struct.pack('=HH', 0, 64) + bytes(64))
    try:
        fcntl.ioctl(fd, MEASURE_VERITY, measurement, True)
    except OSError as exc:
        if exc.errno in (errno.ENODATA, errno.ENOTTY, errno.EOPNOTSUPP):
            raise ValueError("fs-verity is unavailable for this checkpoint") from exc
        raise
    if struct.unpack_from('=HH', measurement) not in ((1, 32), (2, 64)):
        raise ValueError("unsupported fs-verity measurement")


@contextmanager
def immutable_checkpoint(path, expected_size, expected_sha256):
    """Yield a retained read-only fd at offset zero after checking the flat digest."""
    fd = os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_NONBLOCK | os.O_NOCTTY)
    try:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise ValueError("checkpoint requires a regular file")
        require_immutable(fd)
        if expected_size <= 0 or os.fstat(fd).st_size != expected_size:
            raise ValueError("different immutable checkpoint size")
        digest = hashlib.sha256()
        offset = 0
        while offset < expected_size:
            chunk = os.pread(fd, min(1 << 20, expected_size - offset), offset)
            if not chunk:
                raise ValueError("truncated immutable checkpoint")
            digest.update(chunk)
            offset += len(chunk)
        if digest.hexdigest() != expected_sha256:
            raise ValueError("different immutable checkpoint digest")
        yield fd
    finally:
        os.close(fd)
