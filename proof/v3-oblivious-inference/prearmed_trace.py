"""Check timer setup before thread creation and one expiration read before notification."""
import json
import re
import threading
import time

from replay_wake_order import stamp
from notification_trace import WIDTH

CREATE = re.compile(r"timerfd_create\(CLOCK_MONOTONIC, TFD_CLOEXEC\)\s+= (\d+)")
SET = re.compile(r"timerfd_settime\((\d+), TFD_TIMER_ABSTIME, \{it_interval=\{tv_sec=0, tv_nsec=0\}, "
                 r"it_value=\{tv_sec=(\d+), tv_nsec=(\d+)\}\}, NULL\)\s+= 0")
READ = re.compile(r"read\((0x[0-9a-f]+), BUF, (0x[0-9a-f]+)\)\s+= (0x[0-9a-f]+)")
CLOSE = re.compile(r"close\((\d+)\)\s+= 0")


def entry_watcher(pid, session, deadline, watch_padded=False):
    src = session.parent / f"checkpoint.timer.{pid}"

    def watch():
        while time.monotonic_ns() < deadline + WIDTH:
            if src.exists():
                rows = src.read_text().splitlines()
                for row in rows:
                    created = CREATE.fullmatch(row)
                    if created and re.fullmatch(r"read\(" + hex(int(created[1])) + r", 0x[0-9a-f]+, 0x8", rows[-1]):
                        observed = dict(client_pid=pid, timer_fd=int(created[1]), seen_ns=time.monotonic_ns())
                        (session/"timer-entry.json").write_text(json.dumps(observed, indent=2)+"\n")
                        if watch_padded:
                            time.sleep(max(0,(deadline-time.monotonic_ns())/10**9))
                            witness_notification(pid,session)
                        return
            time.sleep(0.01)

    worker = threading.Thread(target=watch, daemon=True)
    worker.start()
    return worker


def witness_notification(pid, session):
    # A pending read on the first timer follows the genuine snapshot or
    # the validated cover reply, depending on the pinned executable.
    path = session.parent/f"checkpoint.timer.{pid}"
    arms = [m for row in path.read_text().splitlines() if (m:=SET.fullmatch(row))]
    if len(arms)!=2:
        raise ValueError("expected both prearmed timers")
    fd,sec,ns = map(int,arms[0].groups())
    target = sec*10**9+ns
    while time.monotonic_ns()<target:
        rows = path.read_text().splitlines()
        if rows and re.fullmatch(rf"read\({fd:#x}, 0x[0-9a-f]+, 0x8",rows[-1]):
            seen = time.monotonic_ns()
            if seen<target:
                evidence = dict(client_pid=pid,timer_fd=fd,seen_ns=seen)
                (session/"notification-entry.json").write_text(json.dumps(evidence,indent=2)+"\n")
            break
        time.sleep(.0005)


def archive(path, session):
    rows = path.read_text().splitlines()
    starts = [i for i, row in enumerate(rows) if stamp(row) is not None]
    if len(starts) != 1 or any(r.startswith(("timerfd_", "clone")) for r in rows[:starts[0]]):
        raise ValueError("unexpected pre-request timer or worker")
    kept = []
    for row in rows[starts[0]:]:
        row = re.sub(r"^((?:read|write|sendto)\(0x[0-9a-f]+, )0x[0-9a-f]+", r"\1BUF", row)
        if row.startswith("clone"):
            row = re.sub(r"((?:stack|tls|child_tidptr|child_tid|parent_tid)=)0x[0-9a-f]+", r"\1ADDR", row)
        kept.append(row)
    (session/"prearmed.trace").write_text("\n".join(kept)+"\n")


def check(session, report):
    from development_profiles import DISPATCH_CLIENTS
    if report["client_sha256"] in DISPATCH_CLIENTS:
        from dispatcher_trace import check as check_dispatcher
        return check_dispatcher(session,report)
    rows = iter((session/"prearmed.trace").read_text().splitlines())
    request = stamp(next(rows, ""))
    entropy = READ.fullmatch(next(rows, ""))
    if request is None or not entropy:
        raise ValueError("missing request wait or entropy read")
    entropy_fd = int(entropy[1],16)
    remaining = 4
    while remaining:
        if not entropy:
            raise ValueError("incomplete entropy read")
        fd, requested, got = (int(x,16) for x in entropy.groups())
        if fd != entropy_fd or requested != remaining or not 0 < got <= remaining:
            raise ValueError("invalid entropy read")
        remaining -= got
        if remaining:
            entropy = READ.fullmatch(next(rows, ""))
    close = CLOSE.fullmatch(next(rows, ""))
    created = CREATE.fullmatch(next(rows, ""))
    armed = SET.fullmatch(next(rows, ""))
    if not close or int(close[1]) != entropy_fd or not created or not armed or created[1] != armed[1]:
        raise ValueError("different timer enrollment")
    fd = int(created[1])
    sec, ns = int(armed[2]), int(armed[3])
    target = sec*10**9+ns
    cut = report["readiness"]["deadline_ns"]
    received = report["readiness"]["observed_ns"]
    if not (ns < 10**9 and request < cut <= target < cut+WIDTH and target <= min(received,2**64-1)):
        raise ValueError("different timer target or early receipt")

    from development_profiles import CUT_QUERY_CLIENT, CUT_QUERY_REAL
    wait_fd = fd
    early_query = report["client_sha256"] in (CUT_QUERY_CLIENT,CUT_QUERY_REAL)
    if early_query:
        second = CREATE.fullmatch(next(rows,""))
        gate = SET.fullmatch(next(rows,""))
        if not second or not gate or gate[1]!=second[1] or int(gate[3])>=10**9:
            raise ValueError("missing cutoff timer")
        wait_fd = int(second[1])
        if wait_fd==fd or int(gate[2])*10**9+int(gate[3])!=cut:
            raise ValueError("cutoff timer differs from the eligibility deadline")
    clone = next(rows, "")
    if clone.startswith("clone3(") and clone.endswith("= -1 ENOSYS (Function not implemented)"):
        clone = next(rows, "")
    child = re.fullmatch(r"clone(?:3)?\(.*\)\s+= (\d+)",clone)
    if not child or "CLONE_THREAD" not in clone or int(child[1]) <= 0:
        raise ValueError("worker was not created after timer setup")
    read = READ.fullmatch(next(rows, ""))
    if not read or tuple(int(x,16) for x in read.groups()) != (wait_fd,8,8):
        raise ValueError("expected successful timer expiration read")
    result = dict(timer_fd=fd, worker_tid=int(child[1]), target_ns=target, offset_ns=target-cut,
                  received_after_target_ns=received-target)
    if early_query:
        result["cutoff_timer_fd"] = wait_fd
    remaining_rows = list(rows)
    from development_profiles import COVER_CLIENT, LOCAL_RECEIPT_CLIENTS
    if report["client_sha256"] == COVER_CLIENT:
        from cover_transport import check_disclosure
        remaining_rows = check_disclosure(session,report,result,remaining_rows)
    elif report["client_sha256"] in LOCAL_RECEIPT_CLIENTS:
        from cover_transport import check_local_ticket
        remaining_rows = check_local_ticket(session,report,result,remaining_rows)
    elif report["client_sha256"] == CUT_QUERY_REAL:
        padded = READ.fullmatch(remaining_rows.pop(0) if remaining_rows else "")
        if not padded or tuple(int(x,16) for x in padded.groups()) != (fd,8,8):
            raise ValueError("genuine notification timer did not follow cutoff")
        witness = session/"notification-entry.json"
        if witness.is_file():
            event = json.loads(witness.read_bytes())
            if (event["client_pid"]!=report["checkpoint_client_pid"] or event["timer_fd"]!=fd
                    or type(event["seen_ns"]) is not int or not cut<=event["seen_ns"]<target):
                raise ValueError("different genuine notification wait")
            result["minimum_snapshot_margin_ns"] = target-event["seen_ns"]
    evidence = session/"checkpoint-queue.json"
    if evidence.is_file():
        from checkpoint_queue_observer import GATE_DELAY
        queue = json.loads(evidence.read_bytes())
        keys = {"client_pid", "queued", "gate_ns", "blocked_write_fd", "seen_ns", "first_drain_start_ns"}
        if set(queue) != keys or any(type(queue[k]) is not int for k in keys):
            raise ValueError("malformed receiver queue observation")
        socket_fd = queue["blocked_write_fd"]
        if (queue["client_pid"] != report["checkpoint_client_pid"] or queue["queued"] <= 0
                or socket_fd <= 2 or socket_fd == fd or queue["gate_ns"] != cut + GATE_DELAY
                or not target <= queue["gate_ns"] <= queue["seen_ns"] <= queue["first_drain_start_ns"] <= received):
            raise ValueError("inconsistent queue gate or observed sender")
        send = re.fullmatch(r"write\((0x[0-9a-f]+), BUF, 0x1\)\s+= 0x1", remaining_rows.pop(0) if remaining_rows else "")
        if not send or int(send[1],16) != socket_fd:
            raise ValueError("different notification write after timer expiration")
        # Later writes on stdout/stderr belong to the private client process.
        remaining_rows = [r for r in remaining_rows if not re.fullmatch(
            r"write\(0x[12], BUF, 0x[0-9a-f]+\)\s+= 0x[0-9a-f]+",r)]
        result["queue_gate"] = dict(queued=queue["queued"], gate_ns=queue["gate_ns"],
                                    blocked_write_fd=socket_fd, read_start_ns=queue["first_drain_start_ns"],
                                    received_after_gate_ns=received-queue["gate_ns"])
    closes = [CLOSE.fullmatch(r) for r in remaining_rows]
    if any(c is None for c in closes) or any(sum(int(c[1])==n for c in closes)!=1 for n in {fd,wait_fd}):
        raise ValueError("unexpected traced events after timer read")
    watch = session/"timer-entry.json"
    if watch.is_file():
        observation = json.loads(watch.read_bytes())
        seen = observation["seen_ns"]
        if (observation["client_pid"] != report["checkpoint_client_pid"] or observation["timer_fd"] != wait_fd
                or type(seen) is not int or not request <= seen < (cut if early_query else target)):
            raise ValueError("live observer did not witness the timer read before expiration")
        result["read_seen_by_ns"] = seen
        result["read_seen_before_cutoff_ns"] = cut-seen
    return result
