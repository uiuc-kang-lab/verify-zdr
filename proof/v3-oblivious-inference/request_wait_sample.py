"""Sample the aligned client's main-thread absolute wait on the trusted Linux host."""
import argparse
import json
import os
from pathlib import Path
import re
import select
import time

from addressed_reference import digest
from public_grant import check as check_grant
from trusted_mailbox_epoch import ALIGNED_CLIENT


def sample(pid, folder):
    proc = Path("/proc") / str(pid)
    with os.fdopen(os.pidfd_open(pid), "rb", buffering=0) as live:
        if digest(proc / "exe") != ALIGNED_CLIENT:
            raise ValueError("different trusted client")
        # Bind the process to the epoch without retaining the rest of its environment.
        env = dict(row.split(b"=", 1) for row in (proc / "environ").read_bytes().split(b"\0") if row)
        role = env[b"V3_TRUSTED_CLIENT_ROLE"].decode()
        deadline = int(env[b"V3_CHECKPOINT_MONOTONIC_NS"])
        limit = time.monotonic() + 15
        while time.monotonic() < limit:
            begin = time.monotonic_ns()
            call = (proc / "syscall").read_text().split()
            end = time.monotonic_ns()
            # Linux x86-64 clock_nanosleep, monotonic clock, absolute target,
            # non-null request pointer and null remaining-time pointer.
            if (len(call) == 9 and call[0] == "230" and
                    [int(x, 0) for x in call[1:3]] == [1, 1] and int(call[3], 0) and int(call[4], 0) == 0):
                if select.select([live], [], [], 0)[0]:
                    raise ValueError("client exited during observation")
                record = dict(client_pid=pid, client_sha256=ALIGNED_CLIENT, role=role, deadline_ns=deadline, syscall="clock_nanosleep",
                              clock="CLOCK_MONOTONIC", flags="TIMER_ABSTIME", begin_ns=begin, end_ns=end)
                (folder / "request-wait.json").write_text(json.dumps(record, indent=2) + "\n")
                return
            time.sleep(0.001)
    raise ValueError("no absolute client sleep observed")


def check(folder, role):
    evidence = json.loads((folder / "request-wait.json").read_bytes())
    pid = evidence["client_pid"]
    if type(pid) is not int or pid <= 0:
        raise ValueError("invalid client PID")
    trace = (folder / f"request-wait.{pid}").read_text()
    match = re.fullmatch(r"clock_nanosleep\(CLOCK_MONOTONIC, TIMER_ABSTIME, "
                         r"\{tv_sec=(\d+), tv_nsec=(\d{1,9})\}, NULL\) = 0\n", trace)
    if not match:
        raise ValueError("expected one completed main-thread absolute wait")
    target = int(match[1])*10**9 + int(match[2])
    report = json.loads((folder / ("owner.json" if role == "cover" else "summary.json")).read_bytes())
    transport = json.loads((folder / "transport.json").read_bytes())
    begin, end = evidence["begin_ns"], evidence["end_ns"]
    if (evidence["client_sha256"] != ALIGNED_CLIENT or report["client_sha256"] != ALIGNED_CLIENT or
            evidence["deadline_ns"] != report["deadline_ns"] or evidence["role"] != role or
            report["trusted_role"] != role or evidence["syscall"] != "clock_nanosleep" or
            evidence["clock"] != "CLOCK_MONOTONIC" or evidence["flags"] != "TIMER_ABSTIME" or
            not transport["first_forwarded_ns"] <= target - 10**9 <= begin <= end < target
            <= transport["request_forwarded_ns"]):
        raise ValueError("wait observation outside the authenticated pre-request interval")
    grant = json.loads((folder / "relay-grant.json").read_bytes())
    outcome = check_grant(grant, transport["request_forwarded_ns"])
    if outcome != {"policy": {"action": "grant", "delay_ms": 0}, "outcome": "accepted"}:
        raise ValueError("expected immediate accepted public grant")
    issue, accepted = (event["at_ns"] for event in grant["host"])
    if not issue <= transport["grant_write_ns"] <= accepted:
        raise ValueError("write outside the recorded grant interval")
    return dict(grant_issue_to_observed_acceptance_ns=accepted-issue,
                preparation_slack_at_least_ns=target-end,
                first_frame_to_clock_arm_ns=target-10**9-transport["first_forwarded_ns"],
                target_to_forwarded_request_ns=transport["request_forwarded_ns"]-target)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pid", type=int, help="main PID of the traced aligned client")
    parser.add_argument("folder", type=Path, help="existing evidence directory")
    args = parser.parse_args()
    if args.pid <= 0 or not args.folder.is_dir():
        parser.error("supply a positive PID and an existing evidence directory")
    sample(args.pid, args.folder)
