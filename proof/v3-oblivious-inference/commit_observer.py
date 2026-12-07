"""Bracket a genuine positive commit by response forwarding and request worker exit."""
import json
from pathlib import Path
import re
import threading
import time


def watch(pid,session,deadline):
    trace=session.parent/f"checkpoint.timer.{pid}"
    def record():
        while time.monotonic_ns()<deadline:
            rows=trace.read_text().splitlines() if trace.exists() else []
            m=next((m for row in rows if (m:=re.fullmatch(r"clone(?:3)?\(.*CLONE_THREAD.*\)\s+= (\d+)",row))),None)
            if m:
                tid=int(m[1])
                task=Path(f"/proc/{pid}/task/{tid}")
                if task.is_dir():
                    break
            time.sleep(.005)
        else:
            return
        while time.monotonic_ns()<deadline:
            if not task.is_dir() and Path(f"/proc/{pid}/task/{pid}").is_dir():
                seen=time.monotonic_ns()
                event=dict(client_pid=pid,tid=tid,worker_gone_by_ns=seen)
                (session/"worker-exit.json").write_text(json.dumps(event,indent=2)+"\n")
                return
            time.sleep(.005)
    worker=threading.Thread(target=record,daemon=True)
    worker.start()
    return worker


def send_indices(forwarding, name):
    """Locate the first and last sends of a frame in a validated call replay."""
    cursor = 0
    for phase in forwarding["phases"]:
        cursor += len(phase["header_recv_returns"]) + len(phase["payload_recv_returns"])
        end = cursor + len(phase["frame_send_returns"])
        if phase["phase"] == name:
            return cursor,end-1
        cursor = end
    raise ValueError(f"missing forwarding phase {name}")


def response_prefix(trace, elapsed_cutoff):
    first,last = send_indices(trace,"response")
    phase, = (p for p in trace["phases"] if p["phase"]=="response")
    counts = phase["frame_send_returns"]
    width = sum(counts)
    accepted = 0
    for n,(begin,end) in zip(counts,trace["observer_monotonic_brackets_ns"][first:last+1]):
        if elapsed_cutoff<=begin:
            break
        if elapsed_cutoff<=end:
            # This pending send requested the whole remaining frame.
            return width
        accepted += n
    return accepted


def bounds(session,report,result,forwarding):
    event=json.loads((session/"worker-exit.json").read_bytes())
    origin=report.get("forwarding_origin_ns",report.get("held_receipt_clock_origin_ns"))
    _,last = send_indices(forwarding,"response")
    before=origin+forwarding["observer_monotonic_brackets_ns"][last][0]
    after=event["worker_gone_by_ns"]
    checkpoint=report["readiness"]
    if (any(type(x) is not int for x in (*event.values(),origin)) or checkpoint["bit"]!=1
            or event["client_pid"]!=report["checkpoint_client_pid"] or event["tid"]!=result["worker_tid"]
            or not 0<=origin<=checkpoint["start_ns"]<=before<=after<checkpoint["deadline_ns"]):
        raise ValueError("invalid bracket for the original protected commit")
    return dict(earliest_ns=before, latest_ns=after, width_ns=after-before,
                minimum_margin_ns=checkpoint["deadline_ns"]-after)
