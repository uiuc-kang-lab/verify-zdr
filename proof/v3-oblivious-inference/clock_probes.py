"""A separate addressed recipient driven by public EOF and its monotonic clock."""
import fcntl
import json
import select
import struct
import sys
import termios
import time

from public_ticks import wait_until

FIRST = 1_127_875_000
RECOUNT = 1_191_875_000
READINESS = 1_528_125_000


def observe(fd, eof):
    calls = []
    poller = select.poll()
    poller.register(fd, select.POLLIN)

    def sample(delay, cmd):
        wait_until(eof + delay)
        before = time.monotonic_ns() - eof
        if cmd == "count":
            value, = struct.unpack("i", fcntl.ioctl(fd, termios.FIONREAD, struct.pack("i", 0)))
        else:
            events = poller.poll(0)
            value = events[0][1] if events else 0
        after = time.monotonic_ns() - eof
        calls.append([delay, cmd, before, after, value])
        return value

    if sample(FIRST, "count"):
        sample(READINESS, "ready")
    else:
        sample(RECOUNT, "count")
    return calls


if __name__ == "__main__":
    print(json.dumps(observe(int(sys.argv[1]), int(sys.argv[2]))))
