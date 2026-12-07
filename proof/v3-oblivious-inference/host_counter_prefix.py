"""Bounds on the counted host tree at each recorded task counter transition."""
import argparse
import json
from pathlib import Path

from host_task_lifecycle import COUNTED, replay


def bounds(record):
    tasks = replay(record)
    if record["format"] != COUNTED:
        raise ValueError("need a complete per-task hardware counter capture")
    low = high = 0
    rows = [(0, low, high)]
    for event, row in enumerate(record["events"], start=1):
        kind, birth = row[0], row[2]
        if kind == "counter_start":
            high += tasks[birth]["instructions"]
        elif kind == "counter_stop":
            low += tasks[birth]["instructions"]
        else:
            continue
        rows.append((event, low, high))
    total = sum(task["instructions"] for task in tasks.values())
    if low != total or high != total:
        raise ValueError("terminal task totals did not close")
    return rows


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("lifecycle", type=Path)
    for event, lower, upper in bounds(json.loads(cli.parse_args().lifecycle.read_bytes())):
        print(event, lower, upper)
