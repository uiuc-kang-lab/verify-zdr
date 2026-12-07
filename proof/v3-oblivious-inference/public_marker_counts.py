"""Capture or independently replay five local public birth markers for each implementation."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from host_birth_sweeps import cut, interval
from host_task_lifecycle import capture, replay, require
from late_input_control import MARKER
from private_completion_counts import exchange
from public_marker import check_enrollment

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / "public-marker-pmu.json.gz"
MODES = ("late", "pthread")
FIELDS = (MARKER, "before_request_tid", "before_last_request_byte_tid",
          "response_first_byte_tid", "response_received_tid")


def collect():
    result = {}
    with TemporaryDirectory() as dirname:
        for mode in MODES:
            path = Path(dirname) / f"{mode}.json"
            trace, status = capture([sys.executable, "-B", str(HERE / "test_host_receipt_sweeps.py"),
                                     mode, str(path)], True, birth_sweeps=True)
            require(status == 0, "marker control exited unsuccessfully")
            result[mode] = dict(trace=trace, host=json.loads(path.read_bytes()))
    return result


def compare(records):
    require(set(records) == set(MODES), "different marker control inventory")
    prices = {}
    for mode in MODES:
        trace = records[mode]["trace"]
        host = records[mode]["host"]
        challenge = host["public_challenge"]
        require(trace["challenge_sha256"] == sha256(bytes.fromhex(challenge)).hexdigest(),
                "trace challenge differs from control")
        require(("public_marker_profile" in host) == (mode == "pthread"), "different marker mode")
        check_enrollment(host, required=(mode == "pthread"))
        exchange(trace, host, challenge)
        tasks = replay(trace)
        markers = []
        for field in FIELDS:
            matches = [birth for birth, task in tasks.items() if task["parent"] == 1 and
                       task["kind"] == "clone" and task["tid"] == host[field]]
            require(len(matches) == 1, "ambiguous marker lifetime")
            markers.append(matches[0])
        require(markers == sorted(set(markers)), "marker order differs")
        opening = cut(trace, tasks, markers[0])
        first_response = cut(trace, tasks, markers[3])
        parent = interval(opening, first_response)["per_task"][1]
        require(parent[0] == parent[1], "parent interval is inexact")
        prices[mode] = dict(child_lifetimes=[tasks[b]["instructions"] for b in markers],
                            parent_first_to_fourth_birth=parent[0])
    return prices


def read(path):
    return json.loads(gzip.decompress(path.read_bytes()))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    opts = cli.add_mutually_exclusive_group()
    opts.add_argument("--collect", type=Path, help="save fresh local PMU records to a new gzip file")
    opts.add_argument("--replay", type=Path, default=ARCHIVE)
    args = cli.parse_args()
    if args.collect is None:
        result = compare(read(args.replay))
    else:
        records = collect()
        result = compare(records)
        with args.collect.open("xb") as output:
            output.write(gzip.compress(json.dumps(records, separators=(",", ":")).encode(), mtime=0))
    print(json.dumps(result, indent=2))
