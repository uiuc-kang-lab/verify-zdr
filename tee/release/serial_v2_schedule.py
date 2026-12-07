"""Serialize the trusted callback boundary of one enrolled V2 epoch."""
from dataclasses import dataclass
from enum import Enum
from threading import Lock
from typing import Callable


class ScheduleError(RuntimeError):
    """The requested action cannot enter this boundary."""


class ScheduleStopped(ScheduleError):
    """The boundary has retired."""


class OperationPending(ScheduleError):
    """An earlier callback is still outstanding."""


class Ending(Enum):
    STOPPED = "stopped"
    FAILED = "failed"
    INTERRUPTED = "interrupted"
    TIMEOUT = "timeout"


Result = int | bool | bytes | None


@dataclass(frozen=True, eq=False)
class Enrollment:
    epoch: str
    address: int


@dataclass(frozen=True)
class Invocation:
    ordinal: int
    action: str


@dataclass(frozen=True)
class Completion:
    invocation: Invocation
    value: Result
    ending: Ending | None = None


@dataclass(frozen=True)
class Cut:
    completed: tuple[Completion, ...]
    outstanding: Invocation | None
    ending: Ending | None


class SerialSchedule:
    """One trusted owner creates this gate for one epoch and mediates its callbacks.

    The lock orders admissions, completions, and the cutoff. Admission is the
    boundary entry. A callback admitted before the cutoff can still execute or
    return later. Its late outcome stays outside the frozen journal. The
    owner manages the actual endpoints and their eventual quiescence.
    """

    def __init__(self, epoch: str):
        if type(epoch) is not str or not epoch:
            raise ValueError("expected the original epoch identifier")
        self._epoch = epoch
        self._lock = Lock()
        self._enrollment: Enrollment | None = None
        self._completed: list[Completion] = []
        self._outstanding: Invocation | None = None
        self._ending: Ending | None = None

    def enroll(self, address: int) -> Enrollment:
        """Retain the only authorized enrollment for this gate's epoch."""
        if type(address) is not int or not 0 <= address < (1 << 64):
            raise ValueError("expected the original enrolled address")
        with self._lock:
            if self._enrollment is not None:
                raise ScheduleError("this gate already enrolled its session")
            self._enrollment = Enrollment(self._epoch, address)
            return self._enrollment

    def _require_owner(self, enrollment: Enrollment) -> None:
        if self._enrollment is None or enrollment is not self._enrollment:
            raise ScheduleError("operation belongs to a different enrollment")

    def _cut(self) -> Cut:
        return Cut(tuple(self._completed), self._outstanding, self._ending)

    def snapshot(self, enrollment: Enrollment) -> Cut:
        """Read the protected reached prefix without issuing a callback."""
        with self._lock:
            self._require_owner(enrollment)
            return self._cut()

    def stop(self, enrollment: Enrollment) -> Cut:
        """Retire without running another callback or waiting for a return."""
        with self._lock:
            self._require_owner(enrollment)
            if self._ending is None:
                self._ending = Ending.STOPPED
            return self._cut()

    def _enter(self, enrollment: Enrollment, action: str) -> Invocation:
        with self._lock:
            self._require_owner(enrollment)
            if self._ending is not None:
                raise ScheduleStopped("the enrolled session has retired")
            if self._outstanding is not None:
                raise OperationPending("another invocation is outstanding")
            if type(action) is not str or not action:
                raise ValueError("expected the authorized operation label")
            call = Invocation(len(self._completed), action)
            self._outstanding = call
            return call

    def _complete(self, call: Invocation, value: Result, ending: Ending | None) -> bool:
        with self._lock:
            if self._ending is not None or self._outstanding is not call:
                return False
            self._completed.append(Completion(call, value, ending))
            self._outstanding = None
            self._ending = ending
            return True

    def invoke(self, enrollment: Enrollment, action: str, callback: Callable[[], Result]) -> Result:
        """Run one already authorized callback, with no automatic retry."""
        call = self._enter(enrollment, action)
        try:
            value = callback()
            if type(value) not in (int, bool, bytes, type(None)):
                raise TypeError("the callback must return an immutable observation")
        except BaseException as error:
            if isinstance(error, InterruptedError):
                ending = Ending.INTERRUPTED
            elif isinstance(error, TimeoutError):
                ending = Ending.TIMEOUT
            else:
                ending = Ending.FAILED
            if self._complete(call, None, ending):
                raise
        else:
            if self._complete(call, value, None):
                return value
        raise ScheduleStopped("the cutoff preceded this return")
