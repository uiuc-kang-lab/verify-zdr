"""Absolute Linux monotonic wakeups for the two public release windows."""
import ctypes
import errno
import os
import time

WIDTH_NS = 256_000_000
STEP_NS = 250_000
WRITE_BASE_NS = 1_000_000_000
CLOSE_BASE_NS = 1_400_000_000


def decode_slots(raw):
    if len(raw) != 3:
        raise ValueError("expected one three-byte release draw")
    word = int.from_bytes(raw, "big")
    return word % 1024, (word // 1024) % 1024


class Timespec(ctypes.Structure):
    _fields_ = [("seconds", ctypes.c_long), ("nanoseconds", ctypes.c_long)]


_clock_sleep = ctypes.CDLL(None).clock_nanosleep
_clock_sleep.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.POINTER(Timespec), ctypes.POINTER(Timespec)]
_clock_sleep.restype = ctypes.c_int


def wait_until(absolute_ns):
    stamp = Timespec(*divmod(absolute_ns, 1_000_000_000))
    while True:
        error = _clock_sleep(time.CLOCK_MONOTONIC, 1, ctypes.byref(stamp), None)  # TIMER_ABSTIME
        if error == 0:
            return
        if error != errno.EINTR:
            raise OSError(error, os.strerror(error))


def dispatch(base_ns, ticket, action, before=None):
    if not 0 <= ticket < WIDTH_NS:
        raise ValueError("release ticket outside public window")
    selected = (ticket + STEP_NS - 1) // STEP_NS
    for index in range(WIDTH_NS // STEP_NS + 1):
        wait_until(base_ns + index * STEP_NS)
        if before is not None:
            before(index)
        if index == selected:
            result = action()
    return result
