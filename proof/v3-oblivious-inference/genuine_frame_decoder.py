"""Private recipient decoder started before the measured genuine client's workers."""
from contextlib import contextmanager
import os
import time

from addressed_reference import BALANCED_GATE, GATED_EXIT, open_exit_helper


@contextmanager
def private_decoder(helper, sealed_fd, *, pin=GATED_EXIT):
    if sealed_fd is None:
        raise ValueError("missing enrolled decoder descriptor")
    child = open_exit_helper(helper, sealed_fd=sealed_fd, pin=pin)
    try:
        if pin == BALANCED_GATE:
            if not os.path.samestat(os.stat(f"/proc/{child.pid}/exe"), os.fstat(sealed_fd)):
                raise ValueError("genuine decoder did not exec the pinned sealed sidecar")
        yield child
    finally:
        child.stdin.close()
        if child.poll() is None:
            child.kill()
        child.wait()
        child.stdout.close()
        child.stderr.close()


def decoder_result(child, deadline, *, pin=GATED_EXIT):
    status = child.wait(timeout=max(0, deadline - time.monotonic()))
    if status not in (0, 65) or child.stderr.read(1):
        raise ValueError("private decoder failed")
    result = dict(pid=child.pid, status=status)
    if pin == BALANCED_GATE:
        result["image_sha256"] = pin
    return result


def completed_frame_writes(lines, fd):
    """Replay only the direct writer's completed syscall returns, excluding handler work."""
    import re
    sent = shorts = interrupted = 0
    base = None
    for row in lines:
        if row.startswith("--- "):
            continue
        call = re.fullmatch(rf"write\({fd:#x}, (0x[0-9a-f]+), (0x[0-9a-f]+)\)\s+= (0x[0-9a-f]+|0|-1 EINTR \(Interrupted system call\))", row)
        if call is None or sent >= 17:
            raise ValueError("unexpected syscall between private frame writes")
        pointer, width, result = call.groups()
        if base is None:
            base = int(pointer, 16)
        if not 0 < base <= 2**64-17 or int(pointer, 16) != base + sent or int(width,16) != 17 - sent:
            raise ValueError("different private frame cursor")
        if result.startswith("-1 EINTR"):
            interrupted += 1
            continue
        count = int(result, 0)
        if not 0 < count <= 17-sent:
            raise ValueError("invalid completed private frame return")
        sent += count
        shorts += int(sent < 17)
    if sent != 17:
        raise ValueError("incomplete private frame")
    return dict(short_writes=shorts, interrupted=interrupted, loop_instructions=7+12*shorts+6*interrupted)


def check_image(report, pin):
    if pin == BALANCED_GATE:
        if report.get("image_sha256") != pin:
            raise ValueError("missing or mismatched balanced decoder identity")
    elif pin != GATED_EXIT or "image_sha256" in report:
        raise ValueError("different genuine decoder profile")


def check_trace(capture, parent, sender_pid, report, size, receipt, *, direct=False, gate_pin=GATED_EXIT):
    import re
    from addressed_reference import check_early_decoder, check_presealed_sidecar
    from sidecar_writer_cost import check as check_writer
    check_image(report, gate_pin)
    keys = {"pid","status","image_sha256"} if gate_pin == BALANCED_GATE else {"pid","status"}
    if (set(report) != keys or any(type(report[k]) is not int for k in ("pid","status"))
            or report["pid"] <= 0 or (not receipt and report["status"] != 65)):
        raise ValueError("invalid genuine frame completion")
    decoder_pid = report["pid"]
    decoder_birth, client_birth = check_early_decoder(parent, decoder_pid, sender_pid)
    def rows(pid):
        return (capture/f"checkpoint.timer.{pid}").read_text().splitlines()
    decoder, producer = rows(decoder_pid), rows(sender_pid)
    def inherited(lines):
        if len(lines) < 2:
            raise ValueError("missing process entry")
        fd = re.fullmatch(r"fcntl\((\d+), F_GETFD\)\s+= 0x1 \(flags FD_CLOEXEC\)", lines[0])
        if not fd or not re.fullmatch(rf"fcntl\({fd[1]}, F_SETFD, 0\)\s+= 0", lines[1]):
            raise ValueError("missing inherited private descriptor")
        return int(fd[1])
    check_presealed_sidecar(parent, decoder, inherited(decoder))
    source = inherited(producer)
    pipes = [(i,m) for i,r in enumerate(parent[:decoder_birth]) if (m := re.fullmatch(
        rf"pipe2\(\[(\d+), {source}\], O_CLOEXEC\)\s+= 0", r))]
    if not pipes:
        raise ValueError("missing decoder input pipe at fork")
    created, pipe = pipes[-1]
    def first_close(fd):
        return next((i for i in range(created+1,len(parent))
                     if re.fullmatch(rf"close\({fd}\)\s+= 0",parent[i])), None)
    read_close, write_close = first_close(pipe[1]), first_close(source)
    if (read_close is None or write_close is None or not decoder_birth < read_close < client_birth < write_close
            or any(re.match(rf"(?:writev?|sendto|sendmsg|sendmmsg)\({source:#x},", r)
                   for r in parent[created+1:write_close])):
        raise ValueError("different private frame pipe lifetime")
    dups = [(i,m) for i,r in enumerate(producer) if (m := re.fullmatch(
        rf"fcntl\({source}, F_DUPFD_CLOEXEC, 3\)\s+= (\d+)",r))]
    if len(dups) != 1:
        raise ValueError("missing private frame writer duplicate")
    start, duplicate = dups[0]
    fd = int(duplicate[1])
    calls = [i for i,r in enumerate(producer) if r.startswith(("write(", "writev("))]
    if not calls or start >= calls[0]:
        raise ValueError("missing private frame write")
    details = {}
    if direct:
        details["direct_write"] = completed_frame_writes(producer[calls[0]:calls[-1]+1],fd)
    elif len(calls) != 1 or not re.fullmatch(
            rf"write\({fd:#x}, 0x[0-9a-f]+, 0x11\)\s+= 0x11", producer[calls[0]]):
        raise ValueError("expected a single fixed private frame from the genuine client")
    if (calls[-1]+1 >= len(producer) or any(r.startswith(f"close({fd})") for r in producer[start+1:calls[-1]])
            or not re.fullmatch(rf"close\({fd}\)\s+= 0", producer[calls[-1]+1])
            or not re.fullmatch(r"exit_group\(0\)\s+= \?", producer[-1])):
        raise ValueError("invalid private frame writer lifetime")
    return dict(producer_write_bytes=17, decoder_cost=check_writer(decoder, size, report["status"], gated=True, balanced=gate_pin == BALANCED_GATE),
                decoder_pid=decoder_pid, decoder_status=report["status"], **details)
