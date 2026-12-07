"""Observe the selected launch and parent hugepage pools before ordinary capture cleanup."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
POOLS = Path("/sys/devices/system/node/node0/hugepages")
SIZES = ("2048", "1048576")


def free_pages():
    return {size: int((POOLS / f"hugepages-{size}kB/free_hugepages").read_text()) for size in SIZES}


def observe(identity, list_enclaves, seconds):
    start = time.monotonic_ns()
    rows = []
    while True:
        before = time.monotonic_ns() - start
        entries = [row for row in list_enclaves() if row["EnclaveID"] == identity]
        if len(entries) > 1:
            raise ValueError("duplicate launch identity")
        pages = free_pages()
        after = time.monotonic_ns() - start
        rows.append({"before_ns": before, "after_ns": after,
                     "state": entries[0]["State"] if entries else None, "free_pages": pages})
        if not entries or after >= seconds * 10**9:
            return rows
        time.sleep(.25)


def collect(bundle, out, seconds):
    if not 1 <= seconds <= 120:
        raise ValueError("observation deadline outside 1 to 120 seconds")
    # Reuse the qualified collector. Insert only parent observations at the
    # reservation boundary and after the existing client and relay return.
    source = (HERE / "host_capture.py").read_text()
    for anchor, inserted in (
        ("    launch=nitro(", "    report['free_before_launch']=free_pages()\n"),
        ("    policy=json.loads(", "    report['free_during_launch']=free_pages()\n"),
        ("\nexcept Exception as exc:", "\n    report['shutdown_observations']=observe(enclave_id,enclaves," + str(seconds) + ")\n"),
    ):
        if source.count(anchor) != 1:
            raise ValueError("changed host capture boundary")
        source = source.replace(anchor, inserted + anchor)
    with tempfile.TemporaryDirectory() as temp:
        entry = Path(temp) / "observe_host.py"
        entry.write_text("import sys\nsys.path.insert(0," + repr(str(HERE))
                         + ")\nfrom shutdown_capture import free_pages,observe\n" + source)
        subprocess.run([sys.executable, "-B", entry, bundle, out], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--seconds", type=int, default=30)
    args = parser.parse_args()
    collect(args.bundle.resolve(), args.out.resolve(), args.seconds)
