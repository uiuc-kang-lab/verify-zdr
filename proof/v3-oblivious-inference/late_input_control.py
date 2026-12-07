"""Host side of the pinned prepared caller's two-packet control protocol."""
from hashlib import sha256
import socket

PROFILE = "input-after-outer-handshake-v1"
MARKER = "input_opening_tid"
FLIGHTS = ("origin-challenge", "origin-offer", "first", "second")


class LateInput:
    def __init__(self, control):
        self.control = control
        self.index = 0
        self.opened = False
        self.transcript = sha256()

    def activate(self):
        if self.index != 0:
            raise ValueError("caller already activated")
        self.control.sendall(b"S")
        self.index = 1

    def forwarded(self, name, data, mark, read_record):
        if self.opened:
            return
        if not 1 <= self.index <= len(FLIGHTS) or name != FLIGHTS[self.index-1]:
            raise ValueError("invalid pre-input flight order")
        self.transcript.update(len(data).to_bytes(4, "big") + data)
        self.index += 1
        if self.index <= len(FLIGHTS):
            return
        mark(self.transcript.hexdigest())
        record = read_record()
        if len(record) != 65:
            raise ValueError("expected a 65-byte record")
        self.control.sendall(record)
        self.control.shutdown(socket.SHUT_WR)
        self.opened = True
