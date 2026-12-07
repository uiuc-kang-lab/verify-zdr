"""Compare covered host retirement at the common byte markers in the signed joined pair."""
import argparse
import json
from hashlib import sha256
from pathlib import Path

from host_birth_sweeps import interval
from host_task_lifecycle import replay, require
from late_input_control import MARKER
from private_completion_counts import exchange, marker_fields
from joined_service_enrollment import release


def compare(report):
    rows = report["trials"]
    arms = {row["public_fixture"]: row for row in rows}
    require(len(rows) == report["qualified"] == 2 and report["failed"] == 0 and
            set(arms) == {"admitted", "refused"}, "expected two distinct qualified draws")
    for row in rows:
        require(row["qualification"] == "passed" and
                row["signed_action"]["service_image_sha256"] == release()["service"]["image"]["image_sha256"],
                "different signed service or trial result")
    comparison = {}
    for marker in ("before_request_tid", "before_last_request_byte_tid", "response_first_byte_tid"):
        counts = {}
        for arm, row in arms.items():
            obs = row["late_opening"]["covered_at_later_markers"][marker]
            for k in ("launcher", "detached", "covered"):
                require(obs[k][0] == obs[k][1], "host marker has interval uncertainty")
            require(obs["covered"][0] == obs["launcher"][0] + obs["detached"][0],
                    "inconsistent host scope at marker")
            counts[arm] = obs["covered"][0]
        comparison[marker] = dict(covered_host=counts,
                                  admitted_minus_refused=counts["admitted"] - counts["refused"])
    return comparison


def attribution(root, report):
    ledgers = {}
    for row in report["trials"]:
        require(row["qualification"] == "passed", "marker attribution needs a qualified trial")
        folder = root / row["id"]
        host = json.loads((folder / "host.json").read_bytes())
        trace = json.loads((folder / "host-lifecycle.json").read_bytes())
        signed = row["signed_action"]["completion"]["challenge"]
        _, samples = exchange(trace, host, signed)
        tasks = replay(trace)
        require(trace["challenge_sha256"] == sha256(bytes.fromhex(signed)).hexdigest(),
                "marker trace belongs to another action")
        labels = dict(samples)
        fields = marker_fields(host)
        names = {1: "launcher_main"}
        for key in ("input_proxy_tid", MARKER, *fields):
            ids = [birth for birth, task in tasks.items()
                   if task["tid"] == host[key] and task["kind"] == "clone" and task["parent"] == 1]
            require(len(ids) == 1 and ids[0] not in names, "ambiguous marker or proxy lifetime")
            names[ids[0]] = "service_proxy" if key == "input_proxy_tid" else "marker_threads"
        for role in ("service", "recipient"):
            ids = [birth for birth, task in tasks.items() if task["tid"] == host[role]["ProcessID"]]
            require(len(ids) == 1 and ids[0] not in names, "ambiguous enclave manager lifetime")
            names[ids[0]] = role + "_manager_family"
        for birth, task in tasks.items():
            if birth not in names:
                parent = names.get(task["parent"])
                names[birth] = parent if parent in ("service_manager_family", "recipient_manager_family") else "other_launcher_tasks"
        previous = labels[(MARKER,)]
        previous_detached = 0
        windows = {}
        for field in fields[:3]:
            current = labels[(field,)]
            sums = dict(launcher_main=0, service_proxy=0, marker_threads=0,
                        service_manager_family=0, recipient_manager_family=0, other_launcher_tasks=0)
            for birth, (low, high) in interval(previous, current)["per_task"].items():
                require(low == high, "per-task interval is unresolved at marker")
                sums[names[birth]] += low
            mark = row["late_opening"]["covered_at_later_markers"][field]
            lo, hi = mark["detached"]
            require(previous_detached <= lo == hi, "detached counter unresolved or regressed")
            sums["detached"] = lo - previous_detached
            windows[field] = sums
            covered = sum(sum(parts.values()) for parts in windows.values())
            require(mark["covered"] == [covered, covered], "marker attribution does not sum to signed replay")
            previous, previous_detached = current, lo
        ledgers[row["id"]] = windows
    return ledgers


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("signed_report", type=Path)
    cli.add_argument("--roles", action="store_true", help="attribute successive windows to task lifetimes")
    args = cli.parse_args()
    report = json.loads(args.signed_report.read_bytes())
    result = attribution(args.signed_report.parent, report) if args.roles else compare(report)
    print(json.dumps(result, indent=2))
