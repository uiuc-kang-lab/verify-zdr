"""A cancellable Linux monotonic deadline armed before the worker starts."""
import ctypes
import os
import select
import threading
import time

from public_ticks import Timespec


class Itimerspec(ctypes.Structure):
    _fields_ = [("interval", Timespec), ("value", Timespec)]


_libc = ctypes.CDLL(None, use_errno=True)
_create = _libc.timerfd_create
_create.argtypes = [ctypes.c_int, ctypes.c_int]
_create.restype = ctypes.c_int
_settime = _libc.timerfd_settime
_settime.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.POINTER(Itimerspec), ctypes.POINTER(Itimerspec)]
_settime.restype = ctypes.c_int


class PublicDeadline:
    def __init__(self, target):
        self.target = target
        self.cancelled = threading.Event()

    def arm(self, when):
        # Zero disarms a timerfd. An elapsed target must already be readable.
        stamp = Itimerspec(Timespec(), Timespec(*divmod(max(1, when), 10**9)))
        if _settime(self.fd, 1, ctypes.byref(stamp), None) < 0:  # TFD_TIMER_ABSTIME
            error = ctypes.get_errno()
            raise OSError(error, os.strerror(error))

    def __enter__(self):
        self.fd = _create(time.CLOCK_MONOTONIC, os.O_CLOEXEC)
        if self.fd < 0:
            error = ctypes.get_errno()
            raise OSError(error, os.strerror(error))
        try:
            self.arm(self.target)
            self.poller = select.poll()
            self.poller.register(self.fd, select.POLLIN)
        except BaseException:
            os.close(self.fd)
            raise
        return self

    def wait(self):
        if self.poller.poll() != [(self.fd, select.POLLIN)]:
            raise OSError("unexpected deadline timer readiness")
        return not self.cancelled.is_set()

    def cancel(self):
        self.cancelled.set()
        self.arm(1)

    def __exit__(self, *args):
        os.close(self.fd)
