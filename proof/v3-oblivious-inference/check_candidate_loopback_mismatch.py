"""Require the offline loopback peer to reject a mismatched request after a genuine zero.

Pass the compiled audit-loopback ELF and its independently enrolled SHA-256.
The normal 181-second response gate stays active. The test reads a credentialed
zero before checking that a confirmed, padded failure failed the peer assertion.
"""
import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
import resource
import socket
import subprocess
import tempfile
import time

from addressed_reference import digest
from candidate_model_control import PROMPT
from checkpoint_observer import DISPATCH_DELAY_NS
from notification_receiver import PASS_PIDFD, receive_packet


def check(probe, pin, runner=()):
    if digest(probe) != pin:
        raise ValueError("different loopback probe")
    with tempfile.TemporaryDirectory() as tmp, ExitStack() as stack:
        work = Path(tmp)
        request = work/"wrong-request"
        request.write_bytes(bytes(1052))
        record = work/"record"
        fixture = Path(__file__).resolve().parent/"dispatcher-cover-absolute-wait-fixture/addressed-reference.json"
        record.write_bytes(bytes.fromhex(json.loads(fixture.read_bytes())["record_hex"]))
        notify = stack.enter_context(socket.socket(socket.AF_UNIX,socket.SOCK_DGRAM))
        notify.setsockopt(socket.SOL_SOCKET,socket.SO_PASSCRED,1)
        notify.setsockopt(socket.SOL_SOCKET,PASS_PIDFD,1)
        notify.settimeout(35)
        notify.bind(str(work/"notify"))
        deadline = time.monotonic_ns()+20_000_000_000
        env = dict(os.environ,V3_TRUSTED_CLIENT_ROLE="genuine",V3_CHECKPOINT_SOCKET=str(work/"notify"),
                   V3_CHECKPOINT_MONOTONIC_NS=str(deadline))
        def disable_core_dump():
            resource.setrlimit(resource.RLIMIT_CORE,(0,0))
        child = stack.enter_context(subprocess.Popen([*runner,probe,record,request],env=env,cwd=work,
            stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,preexec_fn=disable_core_dump))
        stack.callback(child.kill)
        pidfd = stack.enter_context(os.fdopen(os.pidfd_open(child.pid),"rb",buffering=0))
        child.stdin.write(PROMPT)
        child.stdin.close()
        child.stdin = None
        data,stamp,pid,inode = receive_packet(notify)
        if ((data,pid,inode) != (b"\0",child.pid,os.fstat(pidfd.fileno()).st_ino)
                or stamp < deadline+DISPATCH_DELAY_NS):
            raise ValueError("missing genuine credentialed zero")
        stdout,stderr = child.communicate(timeout=250)
        if child.returncode in (0,1) or stdout or b"fixture plaintext mismatch" not in stderr:
            raise ValueError("confirmed failure did not trip the private peer assertion")
        return dict(probe_sha256=pin,credentialed_readiness=0,confirmed_failure_rejected=True)


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("probe",type=Path)
    cli.add_argument("sha256")
    cli.add_argument("--qemu",type=Path)
    args=cli.parse_args()
    print(json.dumps(check(args.probe.resolve(),args.sha256,[args.qemu.resolve()] if args.qemu else []),indent=2))
