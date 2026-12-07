"""Replay the chronological packing-kernel entries of a pinned local encoder."""
import argparse
from contextlib import ExitStack
import hashlib
import json
import mmap
import os
from pathlib import Path
import platform
import struct

from measure_paired_encoder import gated_helper, perf_event, probe_entry, read_count
from trusted_mailbox_epoch import ORDERED_PACK_ENCODER


def timestamps(ring):
    # The task has already exited. No writer can race these head/tail reads.
    head, tail, offset, capacity = struct.unpack_from("=QQQQ", ring, 1024)
    if tail != 0 or head > capacity or offset + capacity > len(ring):
        raise RuntimeError("incomplete sample ring")
    pos = 0
    times = []
    while pos < head:
        kind, _, size = struct.unpack_from("=IHH", ring, offset + pos)
        if kind != 9 or size != 16 or pos + size > head:
            raise RuntimeError(f"unexpected perf record {kind}, size {size}")
        times.append(struct.unpack_from("=Q", ring, offset + pos + 8)[0])
        pos += size
    return times


def trace(helper, prompt, core, probes):
    expected = ("schedule_rows", "piece_calls", "packed_tokens")
    with gated_helper(helper, prompt, core) as (pid, run), ExitStack() as stack:
        streams = []
        for name in expected:
            fd = stack.enter_context(perf_event(pid, helper, probes[name], sample_time=True))
            ring = stack.enter_context(mmap.mmap(fd, mmap.PAGESIZE * 9, flags=mmap.MAP_SHARED,
                                                 prot=mmap.PROT_READ | mmap.PROT_WRITE))
            streams.append((name, fd, ring))
        response = run()
        events = []
        for name, fd, ring in streams:
            times = timestamps(ring)
            count, _ = read_count(fd)
            if count != 261 or len(times) != count:
                raise ValueError(f"incomplete {name} trace, counter {count}, samples {len(times)}")
            events.extend((t, name) for t in times)
    if len({t for t, _ in events}) != len(events):
        raise ValueError("kernel timestamps cannot order every entry")
    labels = [name for _, name in sorted(events)]
    if labels != list(expected) * 261:
        raise ValueError("different kernel call order")
    return dict(input_hex=prompt.hex(), response_sha256=response, complete_cycles=261,
                event_sequence_sha256=hashlib.sha256("\n".join(labels).encode()).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("helper", type=Path)
    parser.add_argument("core", type=int)
    args = parser.parse_args()
    helper = args.helper.resolve()
    assert platform.machine() == "x86_64" and args.core in os.sched_getaffinity(0)
    assert hashlib.sha256(helper.read_bytes()).hexdigest() == ORDERED_PACK_ENCODER
    probes = {name: probe_entry(helper, name) for name in ("schedule_rows","piece_calls","packed_tokens")}
    for prompt in (b"a"*64, b"1"*64, b"<|im_end|>", "Привет!".encode(), b"\xff"):
        print(json.dumps(trace(helper, prompt, args.core, probes)), flush=True)
