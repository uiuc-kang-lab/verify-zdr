"""Measure user instructions from exec through exit for the pinned x86-64 helper."""
import argparse
from contextlib import contextmanager
import ctypes
import hashlib
import json
import os
from pathlib import Path
import platform
import struct
import subprocess
import tempfile

from check_fixed_piece_native import BUDGET_ENCODER
from compare_response_decoder import Image
from trusted_mailbox_epoch import ORDERED_PACK_ENCODER, FULL_OUTPUT_ENCODER, PAIRED_BPE_ENCODER, RECORD_MERGES_ENCODER

ENCODERS = (PAIRED_BPE_ENCODER, BUDGET_ENCODER, FULL_OUTPUT_ENCODER, RECORD_MERGES_ENCODER, ORDERED_PACK_ENCODER)


def probe_entry(helper, event):
    pin = hashlib.sha256(helper.read_bytes()).hexdigest()
    assert pin in ENCODERS
    image = Image(helper, pin)
    suffix = "11fixed_piece14charged_length" if pin != PAIRED_BPE_ENCODER else "11fixed_piece6length"
    offset_in_body = 0
    if event in ("packed_tokens", "global_rounds"):
        assert pin in (RECORD_MERGES_ENCODER, ORDERED_PACK_ENCODER)
        suffix = "16record_segmenter5store" if event == "packed_tokens" else "19record_piece_merges10choose_row"
    if event == "schedule_rows":
        assert pin == ORDERED_PACK_ENCODER
        suffix = "16segment_schedule4read"
    if event == "transfers":
        assert pin == FULL_OUTPUT_ENCODER
        suffix = "16fixed_token_copy8transfer"
    if event in ("output_calls", "output_nonempty", "output_rows"):
        assert pin == BUDGET_ENCODER
        suffix = "13bpe_neighbors12write_result"
        if event == "output_nonempty":
            offset_in_body = 0x1c
        if event == "output_rows":
            offset_in_body = 0x40
    entry, = (addr for name, addr in image.entries.items() if name.endswith(suffix))
    entry += offset_in_body
    base, size, offset = image.sections[".text"]
    assert base <= entry < base + size
    event_type = int(Path("/sys/bus/event_source/devices/uprobe/type").read_text())
    return event_type, offset + entry - base


@contextmanager
def gated_helper(helper, prompt, core):
    # The child blocks before exec. Arm a disabled per-thread event on its
    # PID, enable at exec and retain the descriptor in the parent past exit.
    with tempfile.TemporaryFile() as source, tempfile.TemporaryFile() as output:
        source.write(prompt)
        source.seek(0)
        gate, release = os.pipe()
        pid = os.fork()
        if pid == 0:
            try:
                os.close(release)
                os.sched_setaffinity(0, {core})
                if os.read(gate, 1) != b"G":
                    os._exit(1)
                os.close(gate)
                os.dup2(source.fileno(), 0)
                os.dup2(output.fileno(), 1)
                os.execl(helper, str(helper))
            finally:
                os._exit(1)
        os.close(gate)
        status = None

        def run():
            nonlocal status
            assert status is None
            os.write(release, b"G")
            _, status = os.waitpid(pid, 0)
            if status != 0:
                raise subprocess.SubprocessError(f"helper wait status {status}")
            output.seek(0)
            response = output.read()
            assert len(response) == 1052
            return hashlib.sha256(response).hexdigest()

        try:
            yield pid, run
        finally:
            os.close(release)
            if status is None:
                os.waitpid(pid, 0)


@contextmanager
def perf_event(pid, helper, probe, *, sample_time=False):
    # Disabled until exec, exclude kernel and hypervisor. Read both time
    # fields to detect multiplexing. A sampling descriptor records every hit.
    flags = 1 | (1 << 5) | (1 << 6) | (1 << 12)
    fields = bytearray(128)
    struct.pack_into("=IIQQQQQ", fields, 0, 0, 128, 1, int(sample_time),
                     (1 << 2) if sample_time else 0, 3, flags)
    if probe is not None:
        event_type, offset = probe
        filename = ctypes.create_string_buffer(os.fsencode(helper))
        struct.pack_into("=IIQ", fields, 0, event_type, 128, 0)
        struct.pack_into("=QQ", fields, 56, ctypes.addressof(filename), offset)
    libc = ctypes.CDLL(None, use_errno=True)
    fd = libc.syscall(298, bytes(fields), pid, -1, -1, 0)
    if fd < 0:
        raise OSError(ctypes.get_errno(), "perf_event_open")
    try:
        yield fd
    finally:
        os.close(fd)


def read_count(fd):
    count, enabled, running = struct.unpack("=QQQ", os.read(fd, 24))
    if not running or running != enabled:
        raise RuntimeError("counter was unavailable or multiplexed")
    return count, running


def measure(helper, prompt, core, probe=None, event="instructions"):
    with gated_helper(helper, prompt, core) as (pid, run), perf_event(pid, helper, probe) as fd:
        response = run()
        count, running = read_count(fd)
        return {event: count, "running_ns": running, "response_sha256": response}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("helper", type=Path)
    parser.add_argument("core", type=int)
    parser.add_argument("--repeats", type=int, default=4)
    events = parser.add_mutually_exclusive_group()
    for event in ("packed_tokens", "global_rounds", "piece_calls", "transfers", "output_calls", "output_nonempty", "output_rows"):
        events.add_argument("--" + event.replace("_", "-"), dest="event", action="store_const", const=event)
    parser.set_defaults(event="instructions")
    args = parser.parse_args()
    assert platform.system() == "Linux" and platform.machine() == "x86_64"
    assert hashlib.sha256(args.helper.read_bytes()).hexdigest() in ENCODERS
    assert args.core in os.sched_getaffinity(0) and args.repeats > 0
    cases = [b"a" * 64, b"1" * 64, b"\xff"]
    probe = probe_entry(args.helper, args.event) if args.event != "instructions" else None
    for iteration in range(args.repeats):
        for prompt in cases[iteration % len(cases):] + cases[:iteration % len(cases)]:
            sample = measure(args.helper.resolve(), prompt, args.core, probe, args.event)
            print(json.dumps(dict(core=args.core, iteration=iteration, input_hex=prompt.hex(), **sample)), flush=True)
