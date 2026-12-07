"""Prospective host PMU evidence with live Linux thread-group identities."""
import argparse
import json
import os
from pathlib import Path
import sys

from host_task_lifecycle import (COUNT_FORMATS, EVENTS, _replay, capture, positive,
                                 require, start_ticks)

FORMAT = "linux-ptrace-thread-group-witness-v1"


def observe(kind, tid, birth):
    if kind == "terminal_cont_esrch":
        return [kind, tid, birth]
    status = Path(f"/proc/{tid}/status").read_bytes()
    tgid, = [int(row.split()[1]) for row in status.splitlines() if row.startswith(b"Tgid:")]
    return [kind, tid, birth, tgid, start_ticks(tgid)]


def audit(record):
    require(set(record) == {"format", "trace", "groups"} and record["format"] == FORMAT,
            "missing prospective group observations")
    trace = record["trace"]
    tasks = _replay(trace, require_matching_exit=False)
    observations = record["groups"]
    require(isinstance(observations, list), "invalid group observations")
    groups = {}
    live = {}
    endings = {}
    terminal_cont_esrch = []
    index = 0
    for event, tid, birth, *fields in trace["events"]:
        is_birth = event in ("root", *EVENTS.values())
        if event == "exit":
            del live[tid]
        if not (is_birth or event == "ending"):
            continue
        kind = "birth" if is_birth else "ending"
        require(index < len(observations), "missing group sample")
        row = observations[index]
        index += 1
        require(isinstance(row, list) and len(row) == 5 and row[:3] == [kind, tid, birth]
                and all(positive(n) for n in row[1:]), "bad group sample")
        _, _, _, tgid, ticks = row
        if is_birth:
            live[tid] = birth
        leader = live.get(tgid)
        require(leader is not None and tasks[leader]["ticks"] == ticks, "unknown group leader lifetime")
        if is_birth:
            if leader != birth:
                require(event == "clone" and groups.get(tasks[birth]["parent"]) == leader
                        and groups.get(leader) == leader, "unqualified group membership")
            groups[birth] = leader
        else:
            require(groups[birth] == leader, "group identity changed")
            status, = fields
            require(os.WIFEXITED(status) or os.WIFSIGNALED(status), "invalid exit event status")
            endings[birth] = status
            if index < len(observations) and observations[index] == ["terminal_cont_esrch", tid, birth]:
                require(all(positive(n) for n in observations[index][1:]), "bad resume evidence")
                index += 1
                terminal_cont_esrch.append(birth)
    require(index == len(observations), "extra group sample")
    differences = []
    for birth, task in tasks.items():
        status = task["status"]
        if status == endings[birth]:
            continue
        leader = groups[birth]
        # Report only the narrow observed class. Both actual statuses stay in the trace.
        consistent = (leader != birth and endings[birth] == 0 and os.WIFEXITED(status)
                      and tasks[leader]["status"] == endings[leader] == status)
        differences.append(dict(birth=birth, leader=leader, ending=endings[birth], wait=status,
                                matches_normal_group_exit=consistent))
    return dict(task_count=len(tasks), terminal_cont_esrch=terminal_cont_esrch, root_wait_status=tasks[1]["status"],
                nonzero_wait_statuses=sum(t["status"] != 0 for t in tasks.values()),
                strict_status_qualified=not differences, differences=differences,
                counted_user_instructions=(sum(t["instructions"] for t in tasks.values())
                                           if trace["format"] in COUNT_FORMATS else None))


def attempts(records):
    audits = []
    epochs = set()
    for record in records:
        epoch = record["trace"]["challenge_sha256"]
        require(epoch not in epochs, "duplicate attempt challenge")
        epochs.add(epoch)
        try:
            audits.append(audit(record))
        except ValueError as error:
            audits.append(dict(evidence_error=str(error)))
    return dict(attempts=len(audits),
                failed_launcher_or_lifecycle_qualifications=sum(
                    not a.get("strict_status_qualified", False) or a["root_wait_status"] != 0 for a in audits),
                failed_evidence_checks=sum("evidence_error" in a for a in audits),
                failed_strict_lifecycle_qualifications=sum(not a.get("strict_status_qualified", False)
                                                           for a in audits),
                results=audits)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    modes = cli.add_subparsers(dest="mode", required=True)
    cap = modes.add_parser("capture")
    cap.add_argument("--count-user", action="store_true")
    cap.add_argument("--birth-sweeps", action="store_true")
    from recipient_pair_host import public_nonce
    cap.add_argument("--challenge", type=public_nonce)
    cap.add_argument("output", type=Path)
    cap.add_argument("command", nargs=argparse.REMAINDER)
    check = modes.add_parser("audit")
    check.add_argument("files", nargs="+", type=Path)
    args = cli.parse_args()
    if args.mode == "audit":
        result = attempts([json.loads(p.read_bytes()) for p in args.files])
        print(json.dumps(result, indent=2))
        return int(result["failed_launcher_or_lifecycle_qualifications"] != 0)
    require(not args.output.exists(), "capture already exists")
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    groups = []
    def observe_group(kind, tid, birth):
        groups.append(observe(kind, tid, birth))
    trace, code = capture(command, args.count_user, caller_challenge=args.challenge,
                          birth_sweeps=args.birth_sweeps, group_observer=observe_group)
    record = dict(format=FORMAT, trace=trace, groups=groups)
    with args.output.open("x") as stream:
        json.dump(record, stream, indent=2)
        stream.write("\n")
    result = audit(record)
    if not result["strict_status_qualified"]:
        return 1
    return code if code >= 0 else 128 - code


if __name__ == "__main__":
    sys.exit(main())
