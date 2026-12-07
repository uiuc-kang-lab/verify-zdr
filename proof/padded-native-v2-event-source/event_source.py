"""Project trusted client breakpoint stops to the two V2 notices."""
from dataclasses import dataclass
from enum import Enum, auto
import hashlib
import struct

CLIENT_SHA256 = "108970bd587d6717ce0c644cac67d2ee27af09578134f9c184596e8b69e0cca5"
PROFILE_POLICY_SHA256 = "65b02e2fa311490b41abb3e931f6b88a3454d1811166a981450e6c617fc27012"
PROMPT = {0x1CB84E: False, 0x1CB81E: False, 0x1CB9A0: False, 0x1CB892: True}
COMPLETE = 0x1CA90A
PAGE = 4096


@dataclass(frozen=True)
class Mapping:
    lo: int
    hi: int
    offset: int


def load_bias(binary, mapping):
    if hashlib.sha256(binary).hexdigest() != CLIENT_SHA256:
        raise ValueError("unselected client image")
    table, = struct.unpack_from("<Q", binary, 32)
    size, count = struct.unpack_from("<HH", binary, 54)
    segments = [struct.unpack_from("<IIQQQQQQ", binary, table + i * size) for i in range(count)]
    (_, _, offset, address, _, file_size, mem_size, _), = [
        row for row in segments if row[0] == 1 and row[1] & 1
    ]
    start = address // PAGE * PAGE
    end = (address + file_size + PAGE - 1) // PAGE * PAGE
    if (mapping.lo % PAGE or mapping.lo < start or mapping.offset != offset // PAGE * PAGE
            or mapping.hi - mapping.lo != end - start or file_size != mem_size):
        raise ValueError("different executable mapping")
    if not all(address <= site < address + file_size for site in (*PROMPT, COMPLETE)):
        raise ValueError("notice outside the executable segment")
    return mapping.lo - start


@dataclass(frozen=True)
class Launch:
    # The controller creates this opaque identity with its original child. It
    # must not use a PID alone, which can be reused after termination.
    instance: object
    address: int
    pid: int
    socket_inode: int
    mapping: Mapping
    policy_sha256: str


@dataclass(frozen=True)
class Stop:
    # These fields are supplied only by the trusted tracing controller.
    instance: object
    pid: int
    tid: int
    socket_inode: int
    pc: int
    hardware_execution_breakpoint: bool


@dataclass(frozen=True)
class PromptNotice:
    address: int
    accepted: bool


@dataclass(frozen=True)
class LocalCompletion:
    address: int


class Phase(Enum):
    PROMPT = auto()
    RECEIPT = auto()
    CLOSED = auto()


class EventSource:
    def __init__(self, binary, launch):
        if (launch.address < 0 or launch.pid <= 0 or launch.socket_inode <= 0
                or launch.policy_sha256 != PROFILE_POLICY_SHA256):
            raise ValueError("unselected launch")
        self._bias = load_bias(binary, launch.mapping)
        self._launch = launch
        self._phase = Phase.PROMPT

    def breakpoints(self):
        sites = {Phase.PROMPT: tuple(PROMPT), Phase.RECEIPT: (COMPLETE,), Phase.CLOSED: ()}[self._phase]
        return tuple(self._bias + site for site in sites)

    def observe(self, stop):
        launch = self._launch
        if (stop.instance is not launch.instance or stop.pid != launch.pid or stop.tid != launch.pid
                or stop.socket_inode != launch.socket_inode):
            raise ValueError("stop belongs to another session")
        if not stop.hardware_execution_breakpoint or stop.pc not in self.breakpoints():
            raise ValueError("stop is not an armed event")
        if self._phase is Phase.PROMPT:
            accepted = PROMPT[stop.pc - self._bias]
            self._phase = Phase.RECEIPT if accepted else Phase.CLOSED
            return PromptNotice(launch.address, accepted)
        self._phase = Phase.CLOSED
        return LocalCompletion(launch.address)

    def close(self):
        """Retire the launch on a stop or exit without publishing a notice."""
        self._phase = Phase.CLOSED
