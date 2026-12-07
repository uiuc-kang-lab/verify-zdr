"""Run the enrolled V2 transport through one trusted serial callback gate."""
from dataclasses import dataclass
from enum import Enum
import os
from socket import SHUT_RDWR, socket
from threading import Lock
from typing import Callable, cast

from serial_v2_schedule import Cut, Ending, Invocation, OperationPending, SerialSchedule


class Leg(Enum):
    CLIENT = "client_loopback"
    RELAY = "upstream_relay"


class Method(Enum):
    RECEIVE = "recv"
    SEND = "send"


@dataclass(frozen=True)
class Request:
    ordinal: int
    leg: Leg
    method: Method
    demand: int


@dataclass(frozen=True)
class Return:
    request: Request
    transferred: bytes | None
    ending: Ending | None

    @property
    def count(self) -> int | None:
        return None if self.transferred is None else len(self.transferred)


@dataclass(frozen=True)
class Prefix:
    epoch: str
    address: int
    returned: tuple[Return, ...]
    outstanding: Request | None
    ending: Ending | None


def _request(call: Invocation) -> Request:
    leg, method, demand = call.action.split("/")
    return Request(call.ordinal, Leg(leg), Method(method), int(demand))


class SerialSockets:
    """Mediate two connected sockets already held exclusively by this owner.

    Both legs use the same gate. The trusted controller supplies enrollment and
    retains the protected prefix and must exclude other access to the
    underlying sockets. At termination the adapter freezes the gate, then
    shuts down and closes both legs. Cleanup can leave earlier bytes visible
    to the other peers. A pending record witnesses callback admission.
    Its socket call may still be running
    or may already have transferred bytes that have yet to commit at the gate.
    Each callback invokes the socket API once. Platform and Python-level
    restart behavior inside that invocation follows the selected runtime.
    """

    def __init__(self, epoch: str, address: int, client: socket, relay: socket):
        client_stat = os.fstat(client.fileno())
        relay_stat = os.fstat(relay.fileno())
        if (client_stat.st_dev, client_stat.st_ino) == (relay_stat.st_dev, relay_stat.st_ino):
            raise ValueError("the enrolled legs must own distinct sockets")
        self._legs = {Leg.CLIENT: client, Leg.RELAY: relay}
        self._schedule = SerialSchedule(epoch)
        self._enrollment = self._schedule.enroll(address)
        self._cleanup = Lock()
        self._closed = False

    def _close(self) -> None:
        with self._cleanup:
            if self._closed:
                return
            for stream in self._legs.values():
                try:
                    stream.shutdown(SHUT_RDWR)
                except OSError:
                    pass
                try:
                    stream.close()
                except OSError:
                    pass
            self._closed = True

    def _invoke(self, leg: Leg, method: Method, demand: int, callback: Callable[[], bytes]) -> bytes:
        try:
            value = self._schedule.invoke(self._enrollment, f"{leg.value}/{method.value}/{demand}", callback)
            return cast(bytes, value)
        except OperationPending:
            raise
        except BaseException:
            if self._schedule.snapshot(self._enrollment).ending is not None:
                self._close()
            raise

    def recv(self, leg: Leg, demand: int) -> bytes:
        if type(demand) is not int or demand <= 0:
            raise ValueError("expected a positive receive demand")
        stream = self._legs[leg]

        def receive():
            part = stream.recv(demand)
            if type(part) is not bytes or len(part) > demand:
                raise ValueError("invalid return from the enrolled socket")
            return part

        return self._invoke(leg, Method.RECEIVE, demand, receive)

    def send(self, leg: Leg, data: bytes) -> int:
        if type(data) is not bytes or not data:
            raise ValueError("expected immutable bytes and a positive send demand")
        stream = self._legs[leg]
        demand = len(data)

        def send():
            count = stream.send(data)
            if type(count) is not int or not 0 < count <= demand:
                raise ValueError("enrolled socket send made no valid progress")
            return data[:count]

        accepted = self._invoke(leg, Method.SEND, demand, send)
        return len(accepted)

    def _prefix(self, cut: Cut) -> Prefix:
        returned = tuple(Return(_request(row.invocation), cast(bytes | None, row.value), row.ending)
                         for row in cut.completed)
        pending = None if cut.outstanding is None else _request(cut.outstanding)
        return Prefix(self._enrollment.epoch, self._enrollment.address, returned, pending, cut.ending)

    def snapshot(self) -> Prefix:
        """Read the protected prefix without issuing an operation."""
        return self._prefix(self._schedule.snapshot(self._enrollment))

    def stop(self) -> Prefix:
        """Retire and return the exact committed prefix and any outstanding cut."""
        cut = self._schedule.stop(self._enrollment)
        self._close()
        return self._prefix(cut)
