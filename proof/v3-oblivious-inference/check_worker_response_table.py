"""Regenerate the visit ordinals from complete enrolled post-delivery PC rows."""
import argparse
import json
from pathlib import Path

from check_child_start_table import site_lines


TABLE = Path(__file__).with_name("worker_response_table.rs")
PINS = {
    "disabled": (6935, "2a34df36cc29c3d84016b0227e1904f41ee044a890c6e1fce34ad68e9b7afb7f"),
    "registered": (6949, "cbc9c3e96fa6289baef0c6d6587e70c1f9fe46cde5e979e17678d12066a7c62c"),
}


def render(rows):
    traces = {"disabled": rows["miss"], "registered": rows["match"]}
    lines = site_lines(traces, PINS, Path(__file__).name)
    lines[0] = "//! Generated from the enrolled post-delivery PC rows by check_worker_response_table.py."
    lines = [line.replace("registered", "matched") for line in lines]
    lines += ["pub proof fn boundaries(m:bool)",
              "    ensures sites(m,0xa72a5d)==seq![1int],sites(m,0xa73119)==seq![if m {6949int} else {6935int}],",
              "{}", "}", ""]
    return "\n".join(lines)


def check(rows):
    if render(rows) != TABLE.read_text():
        raise ValueError("different post-delivery visit table")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    rows = json.loads(args.rows.read_text())
    if args.write:
        TABLE.write_text(render(rows))
    else:
        check(rows)
