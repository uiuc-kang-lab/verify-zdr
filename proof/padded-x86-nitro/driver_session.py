"""Replay the signed service session and match the direct release cleanup in its trace."""
import argparse
from datetime import datetime
from decimal import Decimal
import json
from pathlib import Path
import re
import tempfile

import replay_session as session

HERE = session.HERE
PATTERN = re.compile(r'\s*nitro-cli-(\d+)\s+\[(\d+)\]\s+[\w.]+\s+([\d.]+): (\w+) <-(\w+)')
EVENTS = [("ne_enclave_release", "__fput"),
          ("ne_do_request_retry", "ne_enclave_release"), ("ne_do_request", "ne_do_request_retry"),
          ("ne_do_request_retry", "ne_enclave_release"), ("ne_do_request", "ne_do_request_retry"),
          ("ne_enclave_remove_all_mem_region_entries", "ne_mmu_notifier_release"),
          ("ne_enclave_remove_all_mem_region_entries", "ne_enclave_release")]


def trace(text):
    entries = [PATTERN.fullmatch(line) for line in text.splitlines() if line.strip() and not line.startswith("#")]
    if not all(entries) or not entries:
        raise ValueError("invalid trace entry")
    if [(m[4], m[5]) for m in entries] != EVENTS:
        raise ValueError("different cleanup caller or request sequence")
    if not re.search(r'^# entries-in-buffer/entries-written: 7/7\s', text, re.M):
        raise ValueError("incomplete trace buffer")
    ts = [Decimal(m[3]) for m in entries]
    if len({(m[1],m[2]) for m in entries}) != 1 or ts != sorted(ts):
        raise ValueError("different task, CPU or ordering")
    return dict(tid=int(entries[0][1]), cpu=int(entries[0][2]), entries=len(entries),
                release_to_direct_cleanup_us=int((ts[-1]-ts[0])*10**6))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("verifier", type=Path)
    parser.add_argument("pin")
    args = parser.parse_args()
    archive = HERE / "driver-session"
    raw = (archive / "driver.trace").read_text()
    observation = trace(raw)
    try:
        trace(raw.rsplit(" <-ne_enclave_release", 1)[0] + " <-ne_mmu_notifier_release\n")
    except ValueError as exc:
        if str(exc) != "different cleanup caller or request sequence":
            raise
    else:
        raise ValueError("accepted notifier in place of release")
    run = json.loads((archive / "result.json").read_bytes())
    launch = run["launch"]
    term, _ = json.JSONDecoder().raw_decode((archive / "cleanup.log").read_text())
    tids = run["traced_daemon_tids"]
    if (launch["ProcessID"] not in tids or not all(type(t) is int and t > 0 for t in tids)
            or run["state_after_request"] != run["running"] or launch["MemoryMiB"] != 4620
            or term["Terminated"] is not True or term["EnclaveID"] != launch["EnclaveID"]):
        raise ValueError("different traced launch")
    kernel = json.loads((archive / "kernel.json").read_bytes())
    static = (HERE / "parent-release-evidence.json").read_bytes()
    if (json.loads(static)["build_id"] != kernel["build_id"]
            or not kernel["boot_time_unix"] <= datetime.fromisoformat(run["started_utc"]).timestamp()
            <= datetime.fromisoformat(run["finished_utc"]).timestamp() <= kernel["observed_unix"]):
        raise ValueError("different parent kernel or boot interval")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        signed = session.replay(work, args.verifier, args.pin, session.observer(work), archive)
    print(json.dumps(dict(launch=signed, trace=observation, notifier_substitution_rejected=True,
                          parent_release_sha256=session.sha(static),
                          source_sha256={name:session.sha((HERE/name).read_bytes()) for name in
                                         ("driver_capture.py", "driver_session.py", "device_reply.py", "parent_release.py")}),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
