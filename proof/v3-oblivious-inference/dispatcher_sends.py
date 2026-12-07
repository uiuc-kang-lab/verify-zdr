"""Project the enrolled client's per-thread sendto records without copying buffers."""
import argparse
import json
import re
from pathlib import Path

from dispatcher_trace import CLONE

WORD = r"(?:0x[0-9a-f]+|0)"
SEND = re.compile(rf"sendto\(({WORD}), {WORD}, ({WORD}), ({WORD}), {WORD}, {WORD}\)\s+= "
                  rf"(?:({WORD})|-1 ([A-Z][A-Z0-9]+) \([^()]*\))")
FAILED_CLONE = re.compile(r"clone3?\(.*\)\s+= -1 [A-Z][A-Z0-9]+ \([^()]*\)")


def project(path):
    children, calls = [], []
    for line in path.read_text().splitlines():
        if line.startswith(("clone", "<... clone")):
            child = CLONE.fullmatch(line)
            if child:
                children.append(int(child[1]))
            elif not FAILED_CLONE.fullmatch(line):
                raise ValueError("incomplete or unclassified client thread creation")
        if line.startswith(("sendto", "<... sendto")):
            send = SEND.fullmatch(line)
            if not send:
                raise ValueError("incomplete or unclassified client sendto")
            fd, size, flags = (int(send[i], 0) for i in (1, 2, 3))
            calls.append([fd, size, flags, int(send[4], 0) if send[4] else send[5]])
    return dict(children=children, sendto=calls)


def collect(directory, pid):
    parent = project(directory / f"checkpoint.timer.{pid}")
    children = parent["children"]
    if len(children) != 2 or len({pid, *children}) != 3:
        raise ValueError("different dispatcher thread enrollment")
    tasks = {str(pid): parent}
    for tid in children:
        task = project(directory / f"checkpoint.timer.{tid}")
        if task["children"]:
            raise ValueError("additional client threads outside the three-task capture")
        tasks[str(tid)] = task
    return tasks


def check(tasks, pid, dispatcher):
    worker = dispatcher["worker_tid"]
    sender = dispatcher["dispatcher_tid"]
    if set(tasks) != {str(tid) for tid in (pid, worker, sender)} or len(tasks) != 3:
        raise ValueError("missing or unexpected client task")
    count = 0
    candidates = []
    for tid in (pid, worker, sender):
        task = tasks[str(tid)]
        expected_children = [worker, sender] if tid == pid else []
        if (set(task) != {"children", "sendto"} or task["children"] != expected_children
                or not isinstance(task["sendto"], list)):
            raise ValueError("different thread census")
        for row in task["sendto"]:
            if not isinstance(row, list) or len(row) != 4:
                raise ValueError("malformed sendto record")
            fd, size, flags, result = row
            if (any(type(x) is not int or x < 0 for x in (fd, size, flags))
                    or not (type(result) is int and 0 <= result <= size
                            or isinstance(result, str) and re.fullmatch("[A-Z][A-Z0-9]+", result))):
                raise ValueError("invalid sendto arguments or result")
            count += 1
            # Include failed one-byte attempts and one-byte short returns,
            # even on different descriptors. No cross-thread clock is needed.
            if size == 1 or result == 1:
                candidates.append(tid)
    result = "EAGAIN" if "queue_miss" in dispatcher else 1
    if tasks[str(sender)]["sendto"] != [[dispatcher["public_fd"], 1, 0x4040, result]]:
        raise ValueError("different dispatcher sendto")
    if candidates != [sender]:
        raise ValueError("competing one-byte client sendto")
    return dict(tasks=3, sendto_calls=count, sole_candidate_tid=sender)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path, help="raw run containing session/ and checkpoint.timer.TID files")
    args = parser.parse_args()
    session = args.run / "session"
    report = json.loads((session / "summary.json").read_bytes())
    pid = report["checkpoint_client_pid"]
    from dispatcher_trace import check as check_dispatch
    tasks = collect(args.run, pid)
    check(tasks, pid, check_dispatch(session, report))
    print(json.dumps(tasks, indent=2))
