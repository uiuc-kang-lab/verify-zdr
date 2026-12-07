"""Four physical read probes of an exclusively read, single-publication Linux pipe."""
import ctypes
import errno
from functools import lru_cache
import math
import os
from pathlib import Path
import re
import select
import signal
import stat
import time
import threading

from dispatcher_reads import check as check_logical
from mailbox_placement import sealed_image

IMAGE = Path(__file__).with_name("fixed-pipe-reads-x86_64.elf")
PIN = "f5072e977957c54783e510395fd0533d07f5cbac6f77b1300993fe340c1d20ef"
DEMANDS = (1, 3, 1024, 1024)


class Timespec(ctypes.Structure):
    _fields_ = [("sec", ctypes.c_int64), ("nsec", ctypes.c_int64)]

    def ns(self):
        return self.sec * 1_000_000_000 + self.nsec


class Slot(ctypes.Structure):
    _fields_ = [
        ("data", ctypes.c_ubyte * 1024),
        ("count_start", Timespec), ("select_start", Timespec),
        ("read_start", Timespec), ("read_end", Timespec),
        ("used", ctypes.c_int64), ("queued", ctypes.c_int32), ("mask", ctypes.c_uint16),
        ("poll_eintr", ctypes.c_uint32), ("read_eintr", ctypes.c_uint32),
        ("ioctl_eintr", ctypes.c_uint32),
    ]


@lru_cache(maxsize=1)
def load():
    offsets = [field.offset for field in (Slot.count_start, Slot.select_start, Slot.read_start, Slot.read_end,
                                         Slot.used, Slot.queued, Slot.mask, Slot.poll_eintr, Slot.read_eintr, Slot.ioctl_eintr)]
    if offsets != [1024,1040,1056,1072,1088,1096,1100,1104,1108,1112] or ctypes.sizeof(Slot) != 1120:
        raise RuntimeError("unexpected fixed pipe reader ABI")
    with sealed_image(IMAGE, 13024, PIN, "v3-fixed-pipe-reads") as fd:
        # A distinct dlopen name avoids aliasing a previously loaded stage
        # whose now-closed memfd happened to use the same number.
        lib = ctypes.CDLL(f"/proc/thread-self/fd/{fd}")
        fn = lib.fixed_pipe_reads
        addr = ctypes.cast(fn, ctypes.c_void_p).value
        backing = os.fstat(fd)
        for row in Path("/proc/self/maps").read_text().splitlines():
            span, mode, _, device, inode, *_ = row.split()
            begin, end = [int(x, 16) for x in span.split("-")]
            major, minor = [int(x, 16) for x in device.split(":")]
            if (begin <= addr < end and mode == "r-xp" and int(inode) == backing.st_ino
                    and os.makedev(major,minor) == backing.st_dev):
                break
        else:
            raise ValueError("read entry does not belong to the enrolled mapping")
    fn.argtypes = [ctypes.c_int, ctypes.POINTER(Slot), ctypes.c_int64, ctypes.c_int]
    fn.restype = ctypes.c_int
    return fn


class DeferredReads:
    """Prepare before entering the session; format only after its endpoints have closed."""
    def __init__(self,count_before_wait):
        self.fn=load()
        self.slots=(Slot*4)()
        self.count_before_wait=bool(count_before_wait)
        self.binding=None
        self.complete=False

    def take(self,stream,deadline):
        if self.binding is not None:
            raise ValueError("read slots already consumed")
        fd=stream.fileno()
        if not stat.S_ISFIFO(os.fstat(fd).st_mode) or os.fpathconf(fd,"PC_PIPE_BUF")<1024:
            raise ValueError("fixed reads require an atomic-capacity pipe")
        if not math.isfinite(deadline) or deadline<0 or deadline-time.monotonic()>2_147_483:
            raise ValueError("deadline outside the Linux poll timeout range")
        ns=math.ceil(deadline*1_000_000_000)
        self.binding=dict(fd=fd,tid=threading.get_native_id(),slot_base=ctypes.addressof(self.slots),
                          count_before_wait=self.count_before_wait,deadline_ns=ns)
        # An unrelated child exit may restart poll inside the kernel without
        # returning EINTR to this reader. Keep that notification off this
        # thread during the four probes, then restore its complete prior mask.
        previous=signal.pthread_sigmask(signal.SIG_BLOCK,{signal.SIGCHLD})
        try:
            rc=self.fn(fd,self.slots,ns,int(self.count_before_wait))
        finally:
            signal.pthread_sigmask(signal.SIG_SETMASK,previous)
        if rc:
            if rc==-errno.ETIMEDOUT:
                raise TimeoutError("private output read timed out")
            if rc<0:
                raise OSError(-rc,os.strerror(-rc))
            raise ValueError("unexpected fixed pipe reader status")
        self.complete=True

    def collect_child(self,child,deadline,report,reader):
        self.take(reader,deadline)
        tail,err=child.communicate(timeout=max(0,deadline-time.monotonic()))
        if tail:
            raise ValueError("private output after EOF")
        return None,err

    def finish(self,report):
        if not self.complete or "format_begin_ns" in self.binding:
            raise ValueError("fixed pipe capture unavailable")
        self.binding["format_begin_ns"]=time.monotonic_ns()
        physical=physical_rows(self.slots,self.count_before_wait)
        answer,logical=decode(physical)
        report.update(private_output_reads=logical,fixed_pipe_physical_reads=physical,
                      fixed_pipe_reader_sha256=PIN,fixed_pipe_binding=self.binding)
        return answer


def capture(stream,deadline,count_before_wait=False):
    reader=DeferredReads(count_before_wait)
    reader.take(stream,deadline)
    return reader.slots


def physical_rows(slots, count_before_wait):
    rows = []
    if len(slots) != len(DEMANDS):
        raise ValueError("missing physical slots")
    for demand, slot in zip(DEMANDS, slots):
        if not 0 <= slot.used <= demand:
            raise ValueError("invalid bounded read return")
        row = dict(demand=demand, data=bytes(slot.data[:slot.used]).hex(), poll_mask=slot.mask,
                   select_start_ns=slot.select_start.ns(), start_ns=slot.read_start.ns(), end_ns=slot.read_end.ns(),
                   ioctl_eintr=slot.ioctl_eintr, poll_eintr=slot.poll_eintr, read_eintr=slot.read_eintr)
        if count_before_wait:
            row.update(count_start_ns=slot.count_start.ns(), queued_before_wait=slot.queued)
        rows.append(row)
    return rows


def decode(rows):
    """Validate the physical calls and project the logical transcript through its first EOF."""
    if not isinstance(rows,list) or len(rows) != len(DEMANDS):
        raise ValueError("missing four physical read slots")
    counts = "queued_before_wait" in rows[0]
    logical = []
    first_eof = False
    parts = []
    last = 0
    for demand,row in zip(DEMANDS,rows):
        if type(row["demand"]) is not int or row["demand"] != demand:
            raise ValueError("different physical read demand")
        for name in ("ioctl_eintr","poll_eintr","read_eintr"):
            if type(row[name]) is not int or not 0 <= row[name] <= 0xffffffff:
                raise ValueError("invalid interrupted-call counter")
        if counts != ("count_start_ns" in row) or counts != ("queued_before_wait" in row) or (not counts and row["ioctl_eintr"]):
            raise ValueError("inconsistent occupancy probes")
        sample = {k:v for k,v in row.items() if k not in ("ioctl_eintr","poll_eintr","read_eintr")}
        part = bytes.fromhex(row["data"])
        times = [row["select_start_ns"],row["start_ns"],row["end_ns"]]
        if counts:
            times.insert(0,row["count_start_ns"])
        if any(type(t) is not int for t in times) or [last,*times] != sorted([last,*times]):
            raise ValueError("unordered physical read probes")
        if not first_eof:
            logical.append(sample)
            parts.append(part)
            first_eof = not part
        elif part or type(row["poll_mask"]) is not int or row["poll_mask"] != select.POLLHUP or (
                counts and (type(row["queued_before_wait"]) is not int or row["queued_before_wait"] != 0)):
            raise ValueError("inconsistent repeated EOF")
        last = times[-1]
    if not first_eof:
        raise ValueError("atomic output exceeded four read slots")
    answer = b"".join(parts)
    checked = check_logical(logical,answer,0,0)
    if not checked["filled_positive_reads"]:
        raise ValueError("extra short read from a non-atomic source")
    return answer,logical


def collect_stream(stream, deadline, report, count_before_wait=False):
    reader=DeferredReads(count_before_wait)
    reader.take(stream,deadline)
    return reader.finish(report)


def replay_report(report):
    if report.get("fixed_pipe_reader_sha256") != PIN:
        raise ValueError("different fixed pipe reader")
    answer,logical = decode(report["fixed_pipe_physical_reads"])
    bind=report["fixed_pipe_binding"]
    if (set(bind)!={"tid","fd","slot_base","count_before_wait","deadline_ns","format_begin_ns"}
            or any(type(bind[k]) is not int or bind[k]<=0 for k in ("tid","slot_base","format_begin_ns"))
            or type(bind["fd"]) is not int or bind["fd"]<0 or type(bind["deadline_ns"]) is not int or bind["deadline_ns"]<0
            or type(bind["count_before_wait"]) is not bool or bind["count_before_wait"]!=("queued_before_wait" in logical[0])
            or report["fixed_pipe_physical_reads"][-1]["end_ns"]>bind["format_begin_ns"]):
        raise ValueError("invalid native reader binding")
    if report.get("private_output_reads") != logical:
        raise ValueError("logical pipe history differs from physical probes")
    return answer


def check_trace(report,lines):
    """Join an ordinary complete reader call to its four physical kernel probes."""
    replay_report(report)
    rows=report["fixed_pipe_physical_reads"]
    binding=report["fixed_pipe_binding"]
    fd,base=binding["fd"],binding["slot_base"]
    if any(r["poll_eintr"] or r["read_eintr"] or r["ioctl_eintr"] for r in rows):
        raise ValueError("interrupted trace requires restart evidence")
    def clock(line):
        match=re.fullmatch(r"clock_gettime\(CLOCK_MONOTONIC, \{tv_sec=(\d+), tv_nsec=(\d+)\}\)\s+= 0",line)
        return int(match[1])*10**9+int(match[2]) if match else None
    first=rows[0].get("count_start_ns",rows[0]["select_start_ns"])
    indexes=[i for i,line in enumerate(lines) if clock(line)==first]
    if len(indexes)!=1:
        raise ValueError("cannot locate fixed pipe reader clock")
    it=iter(lines[indexes[0]:])
    def take():
        try:
            return next(it)
        except StopIteration as exc:
            raise ValueError("truncated fixed reader trace") from exc
    def timestamp(t):
        if clock(take())!=t:
            raise ValueError("different fixed reader clock")
    def expect(pattern):
        if not re.fullmatch(pattern,take()):
            raise ValueError("different fixed reader syscall")
    for i,(demand,row) in enumerate(zip(DEMANDS,rows)):
        if binding["count_before_wait"]:
            timestamp(row["count_start_ns"])
            expect(rf"ioctl\({fd}, FIONREAD, \[{row['queued_before_wait']}\]\)\s+= 0")
        timestamp(row["select_start_ns"])
        now=clock(take())
        if now is None or not row["select_start_ns"]<=now<=row["start_ns"]:
            raise ValueError("invalid fixed reader timeout clock")
        ms=(max(0,binding["deadline_ns"]-now)+999999)//1000000
        mask={1:"POLLIN",16:"POLLHUP",17:"POLLIN|POLLHUP"}[row["poll_mask"]]
        expect(rf"poll\(\[\{{fd={fd}, events=POLLIN\}}\], 1, {ms}\)\s+= 1 \(\[\{{fd={fd}, revents={re.escape(mask)}\}}\]\)")
        timestamp(row["start_ns"])
        n=len(bytes.fromhex(row["data"]))
        ret=hex(n) if n else "0"
        expect(rf"read\({fd:#x}, {base+1120*i:#x}, {demand:#x}\)\s+= {ret}")
        timestamp(row["end_ns"])
    return dict(physical_read_calls=4,first_eof_slot=len(report["private_output_reads"])-1,
                instructions=348 if binding["count_before_wait"] else 288)


def defer_formatting(source,role):
    """Place formatting after the socket, subprocess, sender and stage context exits."""
    def replace(old,new):
        nonlocal source
        if source.count(old)!=1:
            raise ValueError("different capture placement for fixed reader")
        source=source.replace(old,new)
    end='    (output/"socket-returns.json").write_text('
    if role=="genuine":
        guard=('if child.returncode != 0 or (not report["readiness"]["bit"] and report["genuine_frame_decoder"]["status"] != 65) '
               'or (stdout and report["genuine_frame_decoder"]["status"] != 0) or stdout != (fixture_answer.encode() if report["readiness"]["bit"] else b""):')
        failure='raise ValueError(f"unexpected public response: {stdout!r}, {err!r}")'
        replace('                        '+guard+'\n                            '+failure+'\n','')
        replace('report.update(answer=stdout.decode(), client_exit=child.returncode,','report.update(client_exit=child.returncode,')
        finish='    stdout=fixed_reader.finish(report)\n    '+guard+'\n        '+failure+'\n    report["answer"]=stdout.decode()\n'
    elif role=="cover":
        finish='    signal.finish_fixed_reads()\n'
    else:
        raise ValueError("missing fixed reader role")
    replace(end,finish+end)
    return source
