"""Collect one signed PMU capability probe using an idle, already reserved Nitro core."""
import argparse
import fcntl
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

from recipient_pair_host import CPU_POOL, CPU_ROOT, LOCK, PAGES, cpu_set, launched, nitro

BASE = Path(__file__).resolve().parent
LARGE_PAGES = PAGES.with_name("hugepages-1048576kB")


def resources():
    return {
        "cpu_pool": CPU_POOL.read_text().strip(),
        "online_cpus": (CPU_ROOT / "online").read_text().strip(),
        "small_free": int((PAGES / "free_hugepages").read_text()),
        "large_free": int((LARGE_PAGES / "free_hugepages").read_text()),
        "small_reserved": int((PAGES / "nr_hugepages").read_text()),
        "large_reserved": int((LARGE_PAGES / "nr_hugepages").read_text()),
    }


def capture(image, output):
    enrollment_path = BASE / "guest-counter-fixture" / "guest-image.json"
    enrollment = json.loads(enrollment_path.read_bytes())
    if hashlib.sha256(image.read_bytes()).hexdigest() != enrollment["image_sha256"]:
        raise ValueError("different diagnostic EIF")
    with LOCK.open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        before = resources()
        cpus = sorted(cpu_set(before["cpu_pool"]))
        if len(cpus) != 2 or before["large_free"] < 1 or nitro("describe-enclaves"):
            raise ValueError("expected an idle, preallocated Nitro core and a free 1-GiB hugepage")
        output.mkdir()
        report = {"initial": before}
        try:
            with launched(image, "counter", cpus, 1024, enrollment["pcrs"], report) as cid:
                subprocess.run([sys.executable, "-B", BASE / "guest_counter_probe.py",
                                "collect", str(cid), output / "run"], check=True, timeout=120)
        finally:
            deadline = time.monotonic() + 10
            while resources() != before and time.monotonic() < deadline:
                time.sleep(0.1)
            report["final"] = resources()
            report["remaining_enclaves"] = nitro("describe-enclaves")
            (output / "host.json").write_text(json.dumps(report, indent=2) + "\n")
            if "counter" in report:
                (output / "launch.json").write_text(json.dumps(report["counter"], indent=2) + "\n")
            if report["final"] != before or report["remaining_enclaves"]:
                raise RuntimeError("diagnostic resources differ after teardown")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    capture(args.image, args.output)
