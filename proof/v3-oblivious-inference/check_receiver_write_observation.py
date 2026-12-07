"""Observe post-receipt sendto metadata on two enrolled Linux receiver threads.

This control starts at the fixed harness's latched ticket. A credentialed
stimulus child supplies the public byte and exit status. Genuine application
output travels on client stdout, outside this thread's syscall projection.
"""
import argparse
from contextlib import nullcontext
import json
import os
from pathlib import Path
import re
import select
import subprocess
import sys
import tempfile
import threading
from unittest.mock import patch

import checkpoint_observer as observers
from addressed_reference import DispatchReceiptReference
from dispatcher_sends import project
from sender_exit_trace import check, extract

STIMULUS = """
import socket, sys
sys.stdin.buffer.read(1)
with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as sock:
    sock.sendto(bytes([int(sys.argv[2])]), sys.argv[1])
sys.exit(int(sys.argv[3]))
"""


def exercise(run, role, bit, code, direct, kernel_wait=False):
    session = run / "session"
    session.mkdir()
    path = session / "ready"
    cover = role == "cover"
    if cover:
        observer = DispatchReceiptReference(path, 1, None, start_ns=0, direct_joined_handoff=direct)
        observer.authorized = bit
        observer.ready_record = b"V3A1" + bytes(12) if bit else None
    else:
        observer = observers.DispatcherObserver(path, 1, start_ns=0)
    observer.public_received = observers.ReceiptPublication(observers.PUBLICATION_DELAY_NS)
    observer.use_sender_exit_read_set()
    if kernel_wait:
        observer.use_kernel_notification_wait()
    try:
        with subprocess.Popen([sys.executable, "-c", STIMULUS, str(path), str(bit), str(code)],
                              stdin=subprocess.PIPE) as child:
            observer.thread.start()
            if os.uname().machine == "aarch64":
                from check_arm64_direct_checkpoint import arm_process_inode
                enrollment = patch.object(observers, "enrolled_inode", arm_process_inode)
            else:
                enrollment = nullcontext()
            with enrollment:
                if direct and not cover:
                    observer.enroll_joined_child(child)
                else:
                    observers.CheckpointObserver.enroll_client(observer, child.pid)
            if cover:
                observer.child = child
            status = []
            wait = child.wait
            def record_wait(*args, **kwargs):
                result = wait(*args, **kwargs)
                if threading.current_thread() is observer.thread:
                    status.append(result)
                return result
            with patch.object(child, "wait", side_effect=record_wait):
                child.communicate(b"x", timeout=10)
                observer.thread.join(10)
            if status != ([code] if bit and (cover or direct) else []):
                raise ValueError("wrong status collection on enrolled receiver")
            if observer.thread.is_alive() or child.returncode != code:
                raise ValueError("stimulus or enrolled receiver failed to finish")
        checkpoint = observers.CheckpointObserver.result(observer, bit)
        delivered = False
        if cover and direct:
            if not observer.announced.is_set() or observer.tx is not None or observer.rx is not None:
                raise ValueError("invalid private slot announcement or unexpected datagram endpoint")
            record = observer.take_record()
            delivered = record is not None and record == observer.ready_record
            if observer.take_record() is not None:
                raise ValueError("duplicate joined slot delivery")
        elif cover and select.select([observer.rx], [], [], 0)[0]:
            delivered = observer.rx.recv(17) == observer.ready_record
        if delivered != (cover and bit == 1 and code == 0):
            raise ValueError("unexpected addressed delivery")
        (run / "control.json").write_text(json.dumps(dict(checkpoint=checkpoint,
                tx=observer.tx.fileno() if cover and not direct else None, delivered=delivered, status=status)))
    finally:
        observer.__exit__(None, None, None)


def observe(run, role, bit, code, direct, kernel_wait=False):
    run.mkdir()
    select_call = "select," if os.uname().machine == "x86_64" else ""
    subprocess.run(["strace", "-ff", "-qq", "-o", str(run / "checkpoint.timer"),
                    "-e", f"trace=recvmsg,poll,ppoll,{select_call}pselect6,clock_nanosleep,close,sendto,sendmsg,sendmmsg,write,writev,exit,exit_group",
                    "-e", "raw=sendto,sendmsg,sendmmsg,write,writev", sys.executable, "-B", __file__, "--exercise",
                    str(run), role, str(bit), str(code), str(int(direct)), str(int(kernel_wait))], check=True, timeout=30)
    control = json.loads((run / "control.json").read_bytes())
    reader = json.loads((run / "session/notification-reader.json").read_bytes())
    wait = extract(run)
    check(wait, reader, control["checkpoint"], addressed_send=control["delivered"], require_read_set=True)
    path = run / f"checkpoint.timer.{reader['tid']}"
    rows = path.read_text().splitlines()
    if not re.fullmatch(r'exit\(0\)\s+= \?', rows[-1]):
        raise ValueError("incomplete enrolled receiver thread trace")
    close = rows.index(wait["rows"][-1], rows.index(wait["rows"][0]))
    if any(row.startswith(("sendto", "<... sendto")) for row in rows[:close+1]):
        raise ValueError("unexpected send before the qualified receipt and sender pidfd close")
    if kernel_wait:
        first_recv = next(i for i,row in enumerate(rows) if row.startswith("recvmsg("))
        if any(row.startswith(("poll(", "ppoll(", "select(", "pselect6(")) for row in rows[:first_recv]):
            raise ValueError("unexpected readiness syscall before kernel-timed recvmsg")
    sends = project(path)["sendto"]
    if any(row.startswith(("sendmsg(", "sendmmsg(", "write(", "writev(", "<... sendmsg", "<... sendmmsg", "<... write")) for row in rows):
        raise ValueError("unexpected enrolled receiver output")
    if sends != ([[control["tx"], 16, 0, 16]] if control["delivered"] and not direct else []):
        raise ValueError("receiver send metadata and addressed delivery differ")
    return dict(role=role, bit=bit, child_exit=code, direct_joined_handoff=direct, kernel_notification_wait=kernel_wait, addressed_delivery=control["delivered"],
                receiver_child_status=control["status"],
                receiver_sendto=[dict(size=size, flags=flags, returned=result) for _, size, flags, result in sends])


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--exercise", nargs=6, metavar=("DIR", "ROLE", "BIT", "EXIT", "DIRECT", "KERNEL"), help=argparse.SUPPRESS)
    args = cli.parse_args()
    if args.exercise:
        directory, role, bit, code, direct, kernel = args.exercise
        exercise(Path(directory), role, int(bit), int(code), bool(int(direct)), bool(int(kernel)))
    else:
        with tempfile.TemporaryDirectory() as scratch:
            cases = [observe(Path(scratch) / f"{role}-{bit}-{code}-{direct}-{kernel}", role, bit, code, direct, kernel)
                     for direct,kernel in ((False,False),(True,False),(True,True)) for bit, code in ((1, 0), (0, 0), (1, 1)) for role in ("genuine", "cover")]
        print(json.dumps(dict(arch=os.uname().machine, kernel=os.uname().release, cases=cases), indent=2))
