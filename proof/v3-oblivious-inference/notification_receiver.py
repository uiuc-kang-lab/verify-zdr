"""Collect one local datagram on a separate, prestarted Linux receiver."""
from contextlib import contextmanager
import fcntl
import os
from pathlib import Path
import socket
import struct
import subprocess
import sys
import time


# Linux struct ucred uses pid_t followed by uid_t and gid_t.
CREDENTIALS = struct.Struct("=iII")


# Linux UAPI SO_TIMESTAMPNS_NEW always returns a pair of signed 64-bit words.
TIMESTAMPNS_NEW = 64
TIMESPEC = struct.Struct("=qq")
KERNEL_NOTIFICATION_WAIT = "kernel-recvmsg-v1"
TIMEVAL = struct.Struct("@ll")  # Linux native struct timeval for SO_RCVTIMEO


# Preserve the kernel timespec seconds and nanoseconds separately. Converting
# its full range to scalar nanoseconds would exceed a 64-bit word.
REPORT = struct.Struct("<QQBiIIqIqq")


def encode_report(event):
    clock = event.get("clock")
    seconds, nanos = divmod(clock["packet_realtime_ns"], 1_000_000_000) if clock else (0, 0)
    return REPORT.pack(event["begin_ns"], event["returned_ns"], int(event["byte"], 16),
                       event["pid"], event["uid"], event["gid"], seconds, nanos,
                       clock["sample_realtime_ns"] if clock else 0,
                       clock["after_monotonic_ns"] if clock else 0)


def decode_report(raw, packet_clock):
    if len(raw) != REPORT.size:
        raise ValueError("incomplete or oversized receiver report")
    begin, end, bit, pid, uid, gid, sec, ns, realtime, after = REPORT.unpack(raw)
    event = dict(begin_ns=begin, returned_ns=end, byte=f"{bit:02x}", pid=pid, uid=uid, gid=gid)
    if packet_clock:
        if sec < 0 or ns >= 1_000_000_000:
            raise ValueError("invalid report timespec")
        event["clock"] = dict(packet_realtime_ns=sec*1_000_000_000+ns,
                              sample_realtime_ns=realtime, after_monotonic_ns=after)
    elif sec or ns or realtime or after:
        raise ValueError("unexpected report clock fields")
    return event


def readiness_byte(data):
    if isinstance(data, bytes):
        return len(data) == 1 and data[0] <= 1
    return (data == b"\0") | (data == b"\1")


def readiness_credentials(data, ancillary, flags, accepted=None):
    if (flags & (socket.MSG_TRUNC | socket.MSG_CTRUNC) or len(ancillary) != 1
            or ancillary[0][:2] != (socket.SOL_SOCKET, socket.SCM_CREDENTIALS)
            or len(ancillary[0][2]) != CREDENTIALS.size):
        raise ValueError("incomplete notification or sender credentials")
    pid, uid, gid = CREDENTIALS.unpack(ancillary[0][2])
    if accepted is None:
        valid = readiness_byte(data)
    else:
        # The owner's public protocol phase selects the allowed opcodes.
        valid = False
        for opcode in accepted:
            valid |= data == opcode
    if not valid:
        raise ValueError("invalid readiness datagram")
    return pid, uid, gid


# Linux x86-64 UAPI, including kernels newer than Python's socket headers.
PASS_PIDFD = getattr(socket, "SO_PASSPIDFD", 76)
SCM_PIDFD = getattr(socket, "SCM_PIDFD", 4)
FD = struct.Struct("i")


def enrolled_inode(pid):
    # PIDFD_GET_INFO, version 0 (64 bytes). Probe pidfs support before
    # trusting inode numbers: old anonymous-inode pidfds shared an inode.
    if os.uname().machine != "x86_64" or struct.calcsize("P") != 8:
        raise ValueError("process identity capture requires the x86-64 pidfs ABI")
    fd = os.pidfd_open(pid)
    try:
        info = fcntl.ioctl(fd, 0xc040ff0b, bytes(64))
        mask, _, _, tgid = struct.unpack_from("=QQII", info)
        if not mask & 1 or tgid != pid:
            raise ValueError("different enrolled process")
        return os.fstat(fd).st_ino
    finally:
        os.close(fd)


@contextmanager
def received_packet(sock, *, demand=2, accepted=None, stream_eof=False):
    room = socket.CMSG_SPACE(CREDENTIALS.size) + socket.CMSG_SPACE(FD.size)
    data, ancillary, flags, _ = sock.recvmsg(demand, room, socket.MSG_CMSG_CLOEXEC)
    observed = time.monotonic_ns()
    # recvmsg installs descriptors even on packets we reject. SCM_PIDFD may
    # also contain a negative error code if the kernel could not supply a fd.
    to_close = []
    sender_controls = []
    other = []
    try:
        for level, kind, raw in ancillary:
            if level == socket.SOL_SOCKET and kind in (SCM_PIDFD, socket.SCM_RIGHTS):
                fds = [fd for (fd,) in FD.iter_unpack(raw) if fd >= 0]
                to_close.extend(fds)
                if kind == SCM_PIDFD:
                    sender_controls.append(fds[0] if len(raw) == FD.size and fds else None)
                    continue
            other.append((level, kind, raw))
        if stream_eof and data == b"" and sock.type == socket.SOCK_STREAM:
            yield data, observed, None, None
            return
        pid, _, _ = readiness_credentials(data, other, flags, accepted)
        if len(sender_controls) != 1 or sender_controls[0] is None:
            raise ValueError("missing or ambiguous sender pidfd")
        yield data, observed, pid, sender_controls[0]
    finally:
        for fd in to_close:
            os.close(fd)


def receive_packet(sock):
    with received_packet(sock) as (data, observed, pid, fd):
        return data, observed, pid, os.fstat(fd).st_ino


def receive(sock, packet_clock=False):
    begin = time.monotonic_ns()
    room = socket.CMSG_SPACE(CREDENTIALS.size)
    if packet_clock:
        room += socket.CMSG_SPACE(TIMESPEC.size)
    data, ancillary, flags, _ = sock.recvmsg(2, room)
    end = time.monotonic_ns()
    if packet_clock:
        realtime = time.time_ns()
        after = time.monotonic_ns()
        stamps = [v for level, kind, v in ancillary if (level, kind) == (socket.SOL_SOCKET, TIMESTAMPNS_NEW)]
        if len(stamps) != 1 or len(stamps[0]) != TIMESPEC.size:
            raise ValueError("missing or malformed kernel packet timestamp")
        sec, ns = TIMESPEC.unpack(stamps[0])
        if sec < 0 or not 0 <= ns < 1_000_000_000:
            raise ValueError("invalid kernel timespec")
        ancillary = [a for a in ancillary if a[:2] != (socket.SOL_SOCKET, TIMESTAMPNS_NEW)]
    pid, uid, gid = readiness_credentials(data, ancillary, flags)
    event = dict(begin_ns=begin, returned_ns=end, byte=data.hex(), pid=pid, uid=uid, gid=gid)
    if packet_clock:
        event["clock"] = dict(packet_realtime_ns=sec*1_000_000_000+ns,
                              sample_realtime_ns=realtime, after_monotonic_ns=after)
    return event


def validate(event, pid, deadline):
    fields = {"begin_ns","returned_ns","byte","pid","uid","gid"}
    if isinstance(event, dict) and "clock" in event:
        fields.add("clock")
        clock = event["clock"]
        if (not isinstance(clock, dict) or set(clock) != {"packet_realtime_ns","sample_realtime_ns","after_monotonic_ns"}
                or any(type(v) is not int or v <= 0 for v in clock.values())):
            raise ValueError("invalid packet clock sample")
    if (not isinstance(event, dict) or set(event) != fields
            or any(type(event[k]) is not int for k in fields - {"byte","clock"})
            or not 0 < event["begin_ns"] <= deadline
            or not deadline + 100_000_000 <= event["returned_ns"]
            or ("clock" in event and event["clock"]["after_monotonic_ns"] < event["returned_ns"])
            or event["byte"] not in ("00","01") or type(pid) is not int or not 0 < pid == event["pid"]
            or pid > 0x7fffffff or not 0 <= event["uid"] <= 0xffffffff
            or not 0 <= event["gid"] <= 0xffffffff):
        raise ValueError("different notification source, readiness byte or receive interval")


def stamp_interval(event, gate, drift):
    """Feasible monotonic packet ticks given a bound on the change of clock offset."""
    if type(drift) is not int or drift < 0:
        raise ValueError("clock offset bound must be a nonnegative integer")
    clock = event["clock"]
    delta = clock["sample_realtime_ns"] - clock["packet_realtime_ns"]
    low = max(gate, event["returned_ns"] - delta - drift)
    high = min(event["returned_ns"], clock["after_monotonic_ns"] - delta + drift)
    return (low, high) if low <= high else None


class Receiver:
    def __init__(self, sock, packet_clock=False, cpu=None):
        """A path is bound by the child. A supplied socket is borrowed from the caller."""
        self.sock = sock if isinstance(sock,socket.socket) else None
        self.packet_clock = packet_clock
        inherited = ()
        if self.sock is None:
            argument = os.path.abspath(sock)
        else:
            fd = sock.fileno()
            self.was_blocking = os.get_blocking(fd)
            self.old_timeout = sock.getsockopt(socket.SOL_SOCKET, socket.SO_RCVTIMEO, TIMEVAL.size)
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_PASSCRED, 1)
            if packet_clock:
                sock.setsockopt(socket.SOL_SOCKET, TIMESTAMPNS_NEW, 1)
            argument = str(fd)
            inherited = (fd,)
        command = [sys.executable, "-B", Path(__file__), argument, str(int(packet_clock))]
        if cpu is not None:
            command.append(str(cpu))
        self.process = subprocess.Popen(command, pass_fds=inherited, stdout=subprocess.PIPE, bufsize=0)

    def __enter__(self):
        if self.process.stdout.readline() != b"ready\n":
            self.__exit__(None,None,None)
            raise ValueError("notification receiver failed startup")
        return self

    def result(self, pid, deadline):
        out, _ = self.process.communicate(timeout=250)
        if self.process.returncode:
            raise ValueError("notification receiver failed")
        event = decode_report(out, self.packet_clock)
        validate(event,pid,deadline)
        return event

    def __exit__(self, *_):
        self.process.kill()
        self.process.communicate()
        if self.sock is not None:
            self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_RCVTIMEO, self.old_timeout)
            os.set_blocking(self.sock.fileno(), self.was_blocking)


if __name__ == "__main__":
    address = sys.argv[1]
    owned = os.path.isabs(address)
    with (socket.socket(socket.AF_UNIX,socket.SOCK_DGRAM) if owned else socket.socket(fileno=int(address))) as sock:
        if owned:
            sock.setsockopt(socket.SOL_SOCKET,socket.SO_PASSCRED,1)
            if int(sys.argv[2]):
                sock.setsockopt(socket.SOL_SOCKET,TIMESTAMPNS_NEW,1)
            sock.bind(address)
        # Clear inherited O_NONBLOCK. A positive Python socket timeout polls
        # before recvmsg and exposes a separate readiness observation.
        sock.setblocking(True)
        sock.setsockopt(socket.SOL_SOCKET, socket.SO_RCVTIMEO, TIMEVAL.pack(250, 0))
        if len(sys.argv) == 4:
            cpu = int(sys.argv[3])
            os.sched_setaffinity(0, {cpu})
            if os.sched_getaffinity(0) != {cpu}:
                raise ValueError("unexpected notification receiver affinity")
        print("ready", flush=True)
        report = encode_report(receive(sock, bool(int(sys.argv[2]))))
        if os.write(sys.stdout.fileno(), report) != REPORT.size:
            raise OSError("short receiver report write")
