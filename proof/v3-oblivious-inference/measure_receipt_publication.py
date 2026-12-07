"""Bracket publication on the local Linux dispatcher receiver paths with a fixed zero byte."""
import argparse
import json
import os
from pathlib import Path
import socket
import tempfile

from addressed_reference import DispatchReceiptReference
from checkpoint_observer import CheckpointObserver, DispatcherObserver, MeasuredReceiptPublication


def capture(cover):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "notification"
        if cover:
            observer = DispatchReceiptReference(path, 1, None, start_ns=0)
            observer.authorized = 0
        else:
            observer = DispatcherObserver(path, 1, start_ns=0)
        publication = MeasuredReceiptPublication()
        observer.public_received = publication
        try:
            # Exercise the receiver with real kernel credentials and a local
            # enrolled sender. The non-ready byte needs no Qwen worker or join.
            CheckpointObserver.enroll_client(observer, os.getpid())
            observer.thread.start()
            with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as sender:
                sender.sendto(bytes([0]), str(path))
            observer.thread.join(3)
            if observer.thread.is_alive() or not publication.is_set():
                raise RuntimeError("missing completed receipt publication")
            data, sample = publication.message
            bracket = publication.bracket_ns
            if data != bytes([0]) or not sample <= bracket[0] <= bracket[1]:
                raise RuntimeError("invalid receipt or publication clock bracket")
            return dict(receipt_ns=sample, publication_ns=bracket)
        finally:
            observer.__exit__(None, None, None)


def analyze(report):
    """Count published messages at all distinct receipt-relative threshold cuts."""
    trials = report["trials"]
    if report["clock"] != "CLOCK_MONOTONIC" or not trials:
        raise ValueError("nonempty monotonic receiver trials required")
    arms = {}
    for arm in ("genuine", "cover"):
        spans = []
        for trial in trials:
            row = trial[arm]
            origin = row["receipt_ns"]
            lo, hi = row["publication_ns"]
            if any(type(x) is not int for x in (origin, lo, hi)) or not 0 <= origin <= lo <= hi:
                raise ValueError("invalid publication clock bracket")
            spans.append((lo - origin, hi - origin))
        arms[arm] = spans
    left, right = arms["genuine"], arms["cover"]
    cuts = sorted({t for bounds in left + right for t in bounds})

    def count(spans, end, t):
        return sum(bounds[end] <= t for bounds in spans)

    floor = ceiling = -1
    for t in cuts:
        low = count(left, 1, t) - count(right, 0, t)
        high = count(left, 0, t) - count(right, 1, t)
        if max(low, -high, 0) > floor:
            floor, floor_cut = max(low, -high, 0), t
        if max(high, -low) > ceiling:
            ceiling, ceiling_cut = max(high, -low), t

    # Produce one consistent completion across *all* thresholds. Pairing
    # overlapping intervals is only a heuristic; evaluate the witness itself.
    left_times = [lo for lo, _ in left]
    right_times = [lo for lo, _ in right]
    available = sorted(range(len(right)), key=lambda i: right[i][1])
    for i in sorted(range(len(left)), key=lambda i: left[i][1]):
        lo, hi = left[i]
        for j in available:
            common = max(lo, right[j][0])
            if common <= min(hi, right[j][1]):
                left_times[i] = right_times[j] = common
                available.remove(j)
                break
    witness_gap = max(abs(sum(a <= t for a in left_times) - sum(b <= t for b in right_times))
                      for t in sorted(set(left_times + right_times)))
    return dict(samples_per_arm=len(trials), unavoidable_count_gap=floor,
                unavoidable_cut_ns=floor_cut, maximum_possible_count_gap=ceiling,
                maximum_cut_ns=ceiling_cut, witness_count_gap=witness_gap,
                witness_delays_ns=dict(genuine=left_times, cover=right_times))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--analyze", type=Path, help="analyze an existing receiver capture")
    args = parser.parse_args()
    if args.analyze:
        print(json.dumps(analyze(json.loads(args.analyze.read_bytes())), indent=2))
        raise SystemExit(0)
    # Alternate order. These trials have independent receipt clock samples.
    trials = []
    for i in range(8):
        order = ("genuine", "cover") if i % 2 == 0 else ("cover", "genuine")
        trials.append({arm: capture(arm == "cover") for arm in order})
    print(json.dumps(dict(clock="CLOCK_MONOTONIC", byte=0, trials=trials), indent=2))
