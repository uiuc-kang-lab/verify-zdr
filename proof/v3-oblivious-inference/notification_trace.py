"""Replay the padded client's main-thread absolute waits and optional live entry observation."""
import json
import re
import threading
import time

from replay_wake_order import restarted_stamp, stamp

WIDTH = 1 << 27
ENTERED = re.compile(r"clock_nanosleep\(CLOCK_MONOTONIC, TIMER_ABSTIME, "
                     r"\{tv_sec=(\d+), tv_nsec=(\d+)\},")


def entry_watcher(pid, session, deadline):
    """Take a timestamp after the tracer has printed the notification argument."""
    src = session.parent / f"checkpoint.sleep.{pid}"

    def watch():
        time.sleep(max(0, (deadline-time.monotonic_ns())/10**9))
        until = deadline + WIDTH + 5_000_000_000
        while time.monotonic_ns() < until:
            if src.exists():
                prefix = src.read_text()
                seen = time.monotonic_ns()
                calls = ENTERED.findall(prefix)
                if len(calls) >= 3 and len(prefix.splitlines()) >= 3:
                    # The replay matches this prefix against the final client
                    # trace and checks which call it observed, including retries.
                    if stamp(prefix.splitlines()[-2]) == deadline:
                        event = dict(client_pid=pid, observed_ns=seen, trace_prefix=prefix)
                        (session/"notification-entry.json").write_text(json.dumps(event, indent=2)+"\n")
                        return
            time.sleep(0.0005)

    worker = threading.Thread(target=watch, daemon=True)
    worker.start()
    return worker


def check(session, report):
    pid = report["checkpoint_client_pid"]
    if type(pid) is not int or pid <= 0:
        raise ValueError("invalid checkpoint client process")
    trace = (session / f"checkpoint.sleep.{pid}").read_text()
    waits = []
    pending = None
    for row in trace.splitlines():
        at = stamp(row)
        retry = restarted_stamp(row)
        if retry is not None and pending in (None, retry):
            pending = retry
        elif at is not None and pending in (None, at):
            waits.append(at)
            pending = None
        else:
            raise ValueError("unrecognized or inconsistent client clock wait")
    if pending is not None or len(waits) != 3:
        raise ValueError("expected three completed absolute waits")
    request, checkpoint, target = waits
    observed = report["readiness"]["observed_ns"]
    if (not request < checkpoint == report["readiness"]["deadline_ns"] or
            not checkpoint <= target < checkpoint+WIDTH or target > min(observed, (1 << 64)-1)):
        raise ValueError("invalid checkpoint, notification target or arrival")
    result = dict(window_slots=WIDTH, target_ns=target, offset_ns=target-checkpoint,
                  received_after_target_ns=observed-target)
    path = session / "notification-entry.json"
    if path.is_file():
        entry = json.loads(path.read_bytes())
        prefix = entry["trace_prefix"]
        seen = entry["observed_ns"]
        # The prefix must already include the actual notification argument,
        # even if strace has not printed the syscall return yet.
        if not prefix or not trace.startswith(prefix) or len(prefix.splitlines()) < 3:
            raise ValueError("entry observation does not match client trace")
        last_call = ENTERED.match(prefix.splitlines()[-1])
        if (last_call is None or entry["client_pid"] != pid or type(seen) is not int or
                seen < checkpoint or
                int(last_call[1])*10**9+int(last_call[2]) != target or
                stamp(prefix.splitlines()[-2]) != checkpoint or
                (seen < target and stamp(prefix.splitlines()[-1]) is not None)):
            raise ValueError("entry observation did not capture the notification call")
        result.update(entry_seen_by_ns=seen, entered_by_relative_ns=seen-checkpoint,
                      observed_before_target=seen < target)
    return result
