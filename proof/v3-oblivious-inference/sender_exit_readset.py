"""Wait for one authenticated Linux process pidfd with a single read set."""
import ctypes
import errno
import os
import time

from public_ticks import Timespec


PROFILE = "pselect6-read-set-v1"
EXIT_TIMEOUT_NS = 250_000_000_000
_WORD = ctypes.c_ulong
_WORD_BITS = ctypes.sizeof(_WORD) * 8
_pselect = ctypes.CDLL(None, use_errno=True).pselect
_pselect.argtypes = [ctypes.c_int, ctypes.POINTER(_WORD), ctypes.c_void_p,
                     ctypes.c_void_p, ctypes.POINTER(Timespec), ctypes.c_void_p]
_pselect.restype = ctypes.c_int


def wait_for_sender_exit_read_set(fd, timeout_ns=EXIT_TIMEOUT_NS):
    """The caller retains its open pidfd through all attempts."""
    if (type(fd) is not int or not 0 <= fd < 2**31 - 1
            or type(timeout_ns) is not int or timeout_ns < 0):
        raise ValueError("invalid sender descriptor or wait duration")
    word, offset = divmod(fd, _WORD_BITS)
    bit = 1 << offset
    # The Linux syscall copies ceil(nfds / bits_per_long) words. Allocate
    # precisely that many even when recvmsg installed fd beyond FD_SETSIZE.
    array = _WORD * (word + 1)
    remaining = timeout_ns
    deadline = time.monotonic_ns() + timeout_ns
    while True:
        reads = array()
        reads[word] = bit
        interval = Timespec(*divmod(remaining, 10**9))
        count = _pselect(fd + 1, reads, None, None, ctypes.byref(interval), None)
        if count == 0:
            return False
        if count == 1 and reads[word] == bit:
            return True
        if count != -1:
            raise RuntimeError("unexpected singleton read-set result")
        error = ctypes.get_errno()
        if error != errno.EINTR:
            raise OSError(error, os.strerror(error))
        remaining = deadline - time.monotonic_ns()
        if remaining < 0:
            return False
