"""Compare the kernel's absolute wait arguments across three release-ticket pairs."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

import public_ticks as ticks


def exercise(write, close):
    origin = time.monotonic_ns()
    selected = []
    base = origin
    for ticket in (write, close):
        def mark():
            selected.append(time.monotonic_ns() - base)
            os.write(1, b"release\n")
        ticks.dispatch(base, ticket, mark)
        base += ticks.CLOSE_BASE_NS - ticks.WRITE_BASE_NS
    print(json.dumps([origin, selected]))


def check():
    # Independent transcription of the two public timer ranges, relative to
    # the start of the write window. Include the last wake after each action.
    expected = [base + slot * 250_000 for base in (0, 400_000_000) for slot in range(1025)]
    cases = []
    with tempfile.TemporaryDirectory() as tmp:
        trace = Path(tmp) / "sleeps"
        for write, close in ((0, 255_999_999), (250_000, 250_001), (255_999_999, 0)):
            output = subprocess.check_output(["strace", "-qq", "-o", str(trace), "-e", "trace=clock_nanosleep,write",
                                             sys.executable, "-B", __file__, str(write), str(close)])
            notices = output.splitlines()
            if notices[:-1] != [b"release", b"release"]:
                raise ValueError("callback trace incomplete")
            origin, observed = json.loads(notices[-1])
            after_wait = []
            deadlines = []
            for row in trace.read_text().splitlines():
                if row.startswith("write("):
                    if row.startswith(r'write(1, "release\n", 8)') and row.endswith("= 8"):
                        after_wait.append(len(deadlines))
                    continue
                match = re.fullmatch(r"clock_nanosleep\(CLOCK_MONOTONIC, TIMER_ABSTIME, "
                                     r"\{tv_sec=(\d+), tv_nsec=(\d+)\}, NULL\)\s+= 0", row)
                if match is None:
                    raise ValueError("unexpected monotonic sleep or interruption in control")
                sec, ns = map(int, match.groups())
                deadlines.append(sec * 1_000_000_000 + ns - origin)
            selected_slots = [1 + (write + 249_999) // 250_000, 1026 + (close + 249_999) // 250_000]
            if deadlines != expected or after_wait != selected_slots or len(observed) != 2:
                raise ValueError("public sleep arguments or callback count differ")
            for ticket, actual in zip((write, close), observed):
                if actual < ((ticket + 249_999) // 250_000) * 250_000:
                    raise ValueError("early callback")
            cases.append(dict(write_ticket=write, close_ticket=close, verified_waits=len(deadlines)))
    return cases


if __name__ == "__main__":
    if len(sys.argv) == 1:
        print(json.dumps(check(), indent=2))
    else:
        exercise(*map(int, sys.argv[1:]))
