"""Compare the enrolled notification reader's Linux timer requests with its receipt gate."""
import argparse
import json
from pathlib import Path

from replay_wake_order import restarted_stamp, stamp


def extract(run):
    reader = json.loads((run / "session/notification-reader.json").read_bytes())
    with (run / f"checkpoint.timer.{reader['tid']}").open("rb") as trace:
        rows = [row.decode("ascii").strip() for row in trace if b"clock_nanosleep" in row]
    return {"tid": reader["tid"], "thread_inode": reader["thread_inode"], "rows": rows}


def check(record, reader, checkpoint, client_success_ns=None):
    for key in ("tid", "thread_inode"):
        if type(record.get(key)) is not int or record[key] <= 0 or record[key] != reader[key]:
            raise ValueError("publication timer thread differs from receiver enrollment")
    if checkpoint.get("observed_ns") is None or not checkpoint.get("publication_delay_ns"):
        raise ValueError("publication timer requires a qualified receipt and a visibility gate")
    target = checkpoint["observed_ns"] + checkpoint["publication_delay_ns"]
    rows = record["rows"]
    if not isinstance(rows, list) or not all(isinstance(row, str) for row in rows):
        raise ValueError("invalid publication timer trace")
    for index, row in enumerate(rows):
        if stamp(row) == target:
            break
        if restarted_stamp(row) != target:
            raise ValueError("publisher requested a different absolute deadline")
    else:
        raise ValueError("missing completed absolute wait at the receipt gate")
    result = {"target_ns": target, "interruptions": index}
    later = [stamp(row) for row in rows[index + 1:]]
    if later:
        if client_success_ns is None or any(t is None or not target < t <= client_success_ns for t in later):
            raise ValueError("unaccounted timer after publication")
        result["later_completed_targets_ns"] = later
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path, help="session launch directory containing per-thread traces")
    print(json.dumps(extract(parser.parse_args().run), indent=2))
