"""Measure Linux user-mode PMU counts from exec to exit of the pinned prompt helpers."""
import argparse
from contextlib import ExitStack
from datetime import datetime, timezone
import ctypes
import hashlib
import json
import os
from pathlib import Path
import platform
import struct
import tempfile

from trusted_mailbox_epoch import ALIGNED_ENCODER, PROMPT_ENCODER, digest

# Linux x86-64 perf_event_open ABI. A group read returns the member values
# in open order after the enabled/running times. Reject multiplexed samples.
EVENTS = (("cycles", 0, 0), ("instructions", 0, 1), ("l1d_read_misses", 3, 1 << 16))
INPUTS = {"empty": b"", "hello": b"hello", "unicode64": "\U0001d160".encode()*16,
          "invalid": b"\xff", "overflow65": bytes(65)}


def event(pid, kind, config, leader):
    flags = (1 << 5) | (1 << 6)  # exclude kernel and hypervisor
    if leader == -1:
        flags |= 1 | (1 << 2) | (1 << 12)  # disabled, pinned, enable on exec
    attr = struct.pack("=IIQQQQQ16x", kind, 64, config, 0, 0, 11, flags)
    libc = ctypes.CDLL(None, use_errno=True)
    fd = libc.syscall(298, ctypes.c_char_p(attr), pid, -1, leader, 8)
    if fd < 0:
        error = ctypes.get_errno()
        raise OSError(error, os.strerror(error))
    return fd


def measure(exe, prompt, cpu):
    with ExitStack() as stack:
        source = stack.enter_context(tempfile.TemporaryFile())
        dest = stack.enter_context(tempfile.TemporaryFile())
        source.write(prompt)
        source.seek(0)
        read_fd, write_fd = os.pipe()
        pid = os.fork()
        if pid == 0:
            try:
                os.close(write_fd)
                if os.read(read_fd, 1) == b"G":
                    os.close(read_fd)
                    os.sched_setaffinity(0, {cpu})
                    os.dup2(source.fileno(), 0)
                    os.dup2(dest.fileno(), 1)
                    os.execv(exe, [str(exe), "encode-input"])
            finally:
                os._exit(127)
        os.close(read_fd)
        leader = -1
        try:
            for _, kind, config in EVENTS:
                fd = event(pid, kind, config, leader)
                stack.callback(os.close, fd)
                if leader == -1:
                    leader = fd
            os.write(write_fd, b"G")
        finally:
            os.close(write_fd)
            _, status = os.waitpid(pid, 0)
        if os.waitstatus_to_exitcode(status) != 0:
            raise ValueError("prompt helper failed")
        raw = os.read(leader, 8*(len(EVENTS)+3))
        count, enabled, running, *values = struct.unpack("=6Q", raw)
        if count != len(EVENTS) or enabled != running or running == 0:
            raise ValueError("incomplete PMU scheduling")
        dest.seek(0)
        body = dest.read()
        if len(body) != 1052:
            raise ValueError("incomplete request body")
        return dict(user_counts=dict(zip((e[0] for e in EVENTS), values)),
                    enabled_ns=enabled, running_ns=running, body_sha256=hashlib.sha256(body).hexdigest())


def capture(original, aligned, cpu, repeats):
    if platform.machine() != "x86_64" or cpu not in os.sched_getaffinity(0) or repeats < 1:
        raise ValueError("requires an allowed x86-64 CPU and a positive repeat count")
    if digest(original) != PROMPT_ENCODER or digest(aligned) != ALIGNED_ENCODER:
        raise ValueError("different helper executable")
    cpu_model = None
    for block in Path("/proc/cpuinfo").read_text().strip().split("\n\n"):
        fields = dict(line.split(":", 1) for line in block.splitlines() if ":" in line)
        fields = {key.strip(): value.strip() for key, value in fields.items()}
        if int(fields["processor"]) == cpu:
            cpu_model = fields["model name"]
            break
    if cpu_model is None:
        raise ValueError("missing CPU identity")
    started = datetime.now(timezone.utc).isoformat()
    rows = []
    for run in range(repeats):
        for case, prompt in INPUTS.items():
            pair = {}
            helpers = [("original", original), ("aligned", aligned)]
            if run % 2:
                helpers.reverse()
            for name, exe in helpers:
                pair[name] = measure(exe, prompt, cpu)
            if pair["original"]["body_sha256"] != pair["aligned"]["body_sha256"]:
                raise ValueError("different encoded request")
            rows.append(dict(run=run, case=case, **pair))
    return dict(cpu=cpu, cpu_model=cpu_model, kernel=platform.release(), started_utc=started,
                perf_events={name: dict(type=kind, config=config) for name, kind, config in EVENTS},
                original_sha256=PROMPT_ENCODER,
                aligned_sha256=ALIGNED_ENCODER, scope="user-mode helper exec to exit", rows=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("aligned", type=Path)
    parser.add_argument("--cpu", required=True, type=int)
    parser.add_argument("--repeats", type=int, default=3)
    args = parser.parse_args()
    print(json.dumps(capture(args.original, args.aligned, args.cpu, args.repeats), indent=2))
