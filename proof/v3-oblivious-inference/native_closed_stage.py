"""Pinned x86-64 closed-pipe staging with the private byte count held in native state."""
import ctypes
import os
from functools import lru_cache
from pathlib import Path

from mailbox_placement import sealed_image


IMAGE = Path(__file__).with_name("closed-stage-x86_64.elf")
PIN = "df4f3aa09a625c1cbef41827c487a549203dff7fb3ddec2cf3038d711b16a830"


class State(ctypes.Structure):
    _fields_ = [("data",ctypes.c_ubyte * 1025), ("probe",ctypes.c_ubyte),
                ("used",ctypes.c_uint64)]


@lru_cache(maxsize=1)
def _load():
    if State.used.offset != 1032 or ctypes.sizeof(State) != 1040:
        raise RuntimeError("unexpected native stage ABI")
    with sealed_image(IMAGE,12952,PIN,"v3-closed-stage") as fd:
        library = ctypes.CDLL(f"/proc/self/fd/{fd}")
        identity = os.fstat(fd)
        regions = []
        for row in Path("/proc/self/maps").read_text().splitlines():
            span, mode, offset, device, inode, *_ = row.split()
            major, minor = (int(part,16) for part in device.split(":"))
            if mode == "r-xp" and int(inode) == identity.st_ino and os.makedev(major,minor) == identity.st_dev:
                regions.append(tuple(int(part,16) for part in span.split("-")))
        for function in (library.stage_read,library.stage_forbidden,library.stage_write):
            address = ctypes.cast(function,ctypes.c_void_p).value
            if not any(start <= address < end for start,end in regions):
                raise ValueError("stage function is outside the sealed executable mapping")
    library.stage_read.argtypes = library.stage_write.argtypes = [ctypes.c_int,ctypes.POINTER(State)]
    library.stage_forbidden.argtypes = [ctypes.POINTER(State),ctypes.c_uint]
    return library


class NativeClosedStage:
    def __init__(self):
        self.library = _load()
        self.state = State()
        self.pointer = ctypes.pointer(self.state)

    def read(self, fd):
        if self.library.stage_read(fd,self.pointer) != 0:
            raise ValueError("incomplete or oversized closed decoder pipe")

    def forbidden(self, bit):
        return self.library.stage_forbidden(self.pointer,bit[0])

    def publish(self, fd):
        if self.library.stage_write(fd,self.pointer) != 0:
            raise ValueError("short or failed staged publication")
        return self.state.used

    def publish_complete(self, fd):
        if self.library.stage_write(fd,self.pointer) != 0:
            raise ValueError("short or failed staged publication")


def check_enrollment(events,profile):
    from canonical_candidate_profile import COMPLETION_STAGE_PROFILES, NATIVE_STAGE_PROFILES
    if profile in COMPLETION_STAGE_PROFILES:
        if events.get("native_write_completed") is not True or "bytes" in events:
            raise ValueError("completion-only stage requires its marker and an omitted width")
    elif "native_write_completed" in events:
        raise ValueError("unexpected completion-only stage marker")
    if profile in NATIVE_STAGE_PROFILES:
        if events.get("native_stage_sha256") != PIN:
            raise ValueError("missing enrolled native closed stage")
    elif "native_stage_sha256" in events:
        raise ValueError("unexpected native stage for this profile")

def replay_events(events,profile,reads,capture,supervisor):
    """Reconstruct a private width on replay and bind it to the enrolled raw I/O."""
    from canonical_candidate_profile import COMPLETION_STAGE_PROFILES
    check_enrollment(events,profile)
    if profile not in COMPLETION_STAGE_PROFILES:
        return events
    if (capture is None or not {"closed_source_tid","closed_source_fd","publication_timer_fd",
            "retirement_guard_fd","receipt_timer_fd","combined_timer_floor_ns"} <= events.keys()
            or "poll_masks" not in reads):
        raise ValueError("completion-only replay requires the raw staging and recipient endpoint evidence")
    from staged_dispatch import check_closed_source_trace
    cumulative = reads["cumulative_bytes"]
    result = dict(events)
    del result["native_write_completed"]
    result["bytes"] = cumulative[-1] if cumulative else 0
    check_closed_source_trace(capture,supervisor,result)
    return result


def completion_source(profile,details):
    from canonical_candidate_profile import COMPLETION_STAGE_PROFILES
    if profile not in COMPLETION_STAGE_PROFILES:
        return {}
    if not (details.get("duplicated_pipe_guard") and details.get("public_pipe_after_sender_fork")
            and "recipient_raw_poll_masks" in details):
        raise ValueError("missing completion-only recipient endpoint")
    return {"stage_width_source":"recipient-reads-and-pipe-trace"}
