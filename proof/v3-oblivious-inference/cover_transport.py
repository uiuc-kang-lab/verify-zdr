"""Supply the functionality's single bit after the cover client is blocked reading it."""
import json
import re
import threading
import time


def supply(child, session, deadline, bit):
    writer = child.stdin
    child.stdin = None
    trace = session.parent/f"checkpoint.timer.{child.pid}"

    def send():
        with writer:
            time.sleep(max(0,(deadline-time.monotonic_ns())/10**9))
            while time.monotonic_ns()<deadline+10_000_000_000:
                rows = trace.read_text().splitlines() if trace.exists() else []
                if len(rows)>=2 and re.fullmatch(r"read\(0x[0-9a-f]+, 0x[0-9a-f]+, 0x8\)\s+= 0x8",rows[-2]):
                    pending = re.fullmatch(r"read\((0x[0-9a-f]+), 0x[0-9a-f]+, 0x1",rows[-1])
                    if pending:
                        value = bit() if callable(bit) else bit
                        supplied = time.monotonic_ns()
                        writer.write(bytes([value]))
                        writer.flush()
                        evidence = dict(client_pid=child.pid, bit=value, input_fd=int(pending[1],16), supplied_ns=supplied)
                        (session/"cover-disclosure.json").write_text(json.dumps(evidence,indent=2)+"\n")
                        if callable(bit) and (value or (session/"completed-response.json").is_file()):
                            return
                        pending = pending_response(session.parent,child.pid)
                        (session/"pending-response.json").write_text(json.dumps(pending,indent=2)+"\n")
                        return
                time.sleep(.001)
    worker = threading.Thread(target=send,daemon=True)
    worker.start()
    return worker


def pending_response(directory, pid, private_write=False):
    """Observe the sender return, then a still-pending receive on its worker."""
    sender = directory/f"checkpoint.timer.{pid}"
    until = time.monotonic()+10
    while time.monotonic()<until:
        rows = sender.read_text().splitlines()
        sends = [m for r in rows if (m:=re.fullmatch(r"write\((0x[0-9a-f]+), 0x[0-9a-f]+, 0x1\)\s+= 0x1",r))]
        children = [m for r in rows if (m:=re.fullmatch(r"clone(?:3)?\(.*\)\s+= (\d+)",r))]
        if len(sends)==(2 if private_write else 1) and len(children)==1:
            tid = int(children[0][1])
            child = directory/f"checkpoint.timer.{tid}"
            events = child.read_text().splitlines()
            blocked = re.fullmatch(r"recvfrom\((0x[0-9a-f]+), 0x[0-9a-f]+, 0x32, 0, 0, 0",events[-1]) if events else None
            if blocked:
                return dict(pid=pid, tid=tid, notification_fd=int(sends[-1][1],16),
                            transport_fd=int(blocked[1],16), seen_ns=time.monotonic_ns())
        time.sleep(.001)
    raise ValueError("no pending cover response after the notification write")


THREAD_START=re.compile(r"rt_sigprocmask\(SIG_SETMASK, \[\], NULL, 8\)\s+= 0")
THREAD_END=re.compile(r"rt_sigprocmask\(SIG_BLOCK, ~\[RT_1\], NULL, 8\)\s+= 0")


def worker_body(rows):
    if (len(rows)<3 or not THREAD_START.fullmatch(rows[0]) or not THREAD_END.fullmatch(rows[-2])
            or not re.fullmatch(r"exit\(0\)\s+= \?",rows[-1])
            or any(r.startswith("rt_sigprocmask(") for r in rows[1:-2])):
        raise ValueError("unexpected worker startup or retirement signal mask")
    return rows[1:-2]+rows[-1:]


def archive_worker(directory, session, measured_pid=None, worker=None, *, traced_masks=False):
    if measured_pid is None:
        observation = session/"completed-response.json"
        if not observation.exists():
            observation = session/"pending-response.json"
        tid = json.loads(observation.read_bytes())["tid"]
    elif worker is not None:
        tid=worker
    else:
        coordinator = (directory/f"checkpoint.timer.{measured_pid}").read_text().splitlines()
        tid, = [int(m[1]) for line in coordinator if
                (m:=re.fullmatch(r"clone(?:3)?\(.*CLONE_THREAD.*\)\s+= (\d+)",line))]
    rows = (directory/f"checkpoint.timer.{tid}").read_text().splitlines()
    if traced_masks:
        rows=worker_body(rows)
    if measured_pid is not None:
        first = re.match(r"sendto\((0x[0-9a-f]+),",rows[0])
        if not first:
            raise ValueError("missing worker send")
        binding = dict(pid=measured_pid,tid=tid,transport_fd=int(first[1],16))
        (session/"worker-transport.json").write_text(json.dumps(binding,indent=2)+"\n")
    safe = [re.sub(r"^((?:sendto|recvfrom)\(0x[0-9a-f]+, )0x[0-9a-f]+",r"\1BUF",row) for row in rows]
    (session/"cover-worker.trace").write_text("\n".join(safe)+"\n")


def owner_port_duplicate(row):
    call = re.fullmatch(r"fcntl\(0, F_DUPFD_CLOEXEC, 3\)\s+= (\d+)", row)
    if call is None or int(call[1]) < 3:
        raise ValueError("missing successful owner socket duplication")
    return int(call[1])


def check_worker(session, fd, request_bytes, response_bytes, receipt_bytes, *, traced_exit=False,
                 candidate_cue=None, traced_owner_dup=False):
    captured = (session/"cover-worker.trace").read_text().splitlines()
    if traced_exit and (not captured or not re.fullmatch(r"exit\(0\)\s+= \?",captured.pop())):
        raise ValueError("different enrolled cover worker termination")
    rows = iter(captured)
    result = []
    if candidate_cue is None:
        transfers = (("sendto",4),("sendto",request_bytes),("recvfrom",4+response_bytes),
                     ("sendto",4),("sendto",receipt_bytes))
    else:
        # The enrolled canonical client submits single framed slices. Its
        # response read is reachable only after the owner's A write succeeds.
        if not candidate_cue:
            raise ValueError("completed candidate response lacks its request cue")
        transfers = (("sendto",4+request_bytes),("recvfrom",4+response_bytes),("sendto",4+receipt_bytes))
    for op, width in transfers:
        if op == "recvfrom" and candidate_cue:
            duplicate = owner_port_duplicate(next(rows, "")) if traced_owner_dup else None
            cue = re.fullmatch(r"write\((0x[0-9a-f]+), (?:BUF|0x[0-9a-f]+), 0x1\)\s+= 0x1",next(rows,""))
            if (not cue or (port := int(cue[1],16)) <= 2 or port == fd
                    or (duplicate is not None and duplicate != port) or not re.fullmatch(
                    rf"close\({port}\)\s+= 0",next(rows,""))):
                raise ValueError("different candidate request cue or temporary descriptor closure")
        remaining = width
        parts = []
        flags = "0x4000" if op=="sendto" else "0"
        pattern = re.compile(rf"{op}\({fd:#x}, BUF, (0x[0-9a-f]+), {flags}, 0, 0\)\s+= (0x[0-9a-f]+)")
        while remaining:
            m = pattern.fullmatch(next(rows,""))
            if not m or int(m[1],16)!=remaining or not 0<int(m[2],16)<=remaining:
                raise ValueError("invalid cover worker transfer")
            parts.append(int(m[2],16))
            remaining -= parts[-1]
        result.append(parts)
    if not re.fullmatch(rf"close\({fd}\)\s+= 0",next(rows,"")) or list(rows):
        raise ValueError("incomplete cover worker socket closure")
    return result


def check_disclosure(session, report, result, rows):
    disclosure = json.loads((session/"cover-disclosure.json").read_bytes())
    completed = session/"completed-response.json"
    finished_before_cut = completed.is_file()
    pending = json.loads((completed if finished_before_cut else session/"pending-response.json").read_bytes())
    supplied = disclosure["supplied_ns"]
    entry = pending["seen_ns"]
    input_fd, transport_fd = disclosure["input_fd"], pending["transport_fd"]
    if finished_before_cut:
        match = re.fullmatch(r"write\((0x[0-9a-f]+), BUF, 0x1\)\s+= 0x1",rows[2]) if len(rows)>=3 else None
        if not match or not (session/"addressed-reference.json").is_file():
            raise ValueError("missing addressed disclosure or send")
        send_fd = int(match[1],16)
        # A completed worker can close its socket before stdin is duplicated.
        ordered = report["readiness"]["start_ns"]<=entry<report["readiness"]["deadline_ns"]
    else:
        send_fd = pending["notification_fd"]
        ordered = supplied<=entry and input_fd!=transport_fd
    if (any(type(x) is not int for x in (*disclosure.values(),*pending.values()))
            or pending["pid"] != disclosure["client_pid"] or pending["pid"] != report["checkpoint_client_pid"]
            or pending["tid"] != result["worker_tid"] or disclosure["bit"] != report["readiness"]["bit"]
            or not result["target_ns"] <= supplied <= report["readiness"]["observed_ns"] or not ordered
            or len({send_fd,transport_fd,result["timer_fd"]})!=3 or input_fd in (send_fd,result["timer_fd"])
            or min(input_fd,send_fd,transport_fd)<=2):
        raise ValueError("inconsistent externally supplied cover disclosure")
    required = [rf"read\({input_fd:#x}, BUF, 0x1\)\s+= 0x1",rf"close\({input_fd}\)\s+= 0",
                rf"write\({send_fd:#x}, BUF, 0x1\)\s+= 0x1"]
    for pattern in required:
        if not rows or not re.fullmatch(pattern,rows.pop(0)):
            raise ValueError("cover notification did not follow ideal input")
    sizes = report["observed_payload_bytes"]
    result["cover_transport"] = dict(bit=disclosure["bit"], supplied_ns=supplied,
        **({"cover_socket_closed_by_ns":entry} if finished_before_cut else {"cover_response_still_pending_seen_ns":entry}),
        worker_returns=check_worker(session,transport_fd,sizes["request"],sizes["response"],sizes["receipt"]))
    # Process diagnostics on stderr may follow the single notification when the bit is zero.
    return [r for r in rows if not re.fullmatch(r"write\(0x2, BUF, 0x[0-9a-f]+\)\s+= 0x[0-9a-f]+",r)]


if __name__ == "__main__":
    import argparse
    from pathlib import Path
    cli = argparse.ArgumentParser(description=pending_response.__doc__)
    cli.add_argument("directory",type=Path)
    cli.add_argument("pid",type=int)
    args = cli.parse_args()
    print(json.dumps(pending_response(args.directory,args.pid),indent=2))


def check_local_ticket(session, report, result, rows, *, candidate_cue=None, traced_owner_dup=False):
    ticket = json.loads((session/"local-ticket.json").read_bytes())
    ready = report["readiness"]
    local = ticket["local_receipt"]
    early_query = "cutoff_timer_fd" in result
    earliest = ready["deadline_ns"] if early_query else result["target_ns"]
    if (set(ticket) != {"client_pid","local_receipt","sampled_ns","supplied_ns","bit"}
            or any(type(x) is not int for x in ticket.values())
            or ticket["client_pid"] != report["checkpoint_client_pid"]
            or not 0 <= ticket["bit"] == ready["bit"] <= local <= 1
            or not earliest <= ticket["sampled_ns"] <= ticket["supplied_ns"] <= ready["observed_ns"]):
        raise ValueError("inconsistent local receipt exchange")
    def transfer(op):
        m = re.fullmatch(rf"{op}\((0x[0-9a-f]+), BUF, 0x1\)\s+= 0x1",rows.pop(0) if rows else "")
        if not m:
            raise ValueError("missing one-byte checkpoint transfer")
        return int(m[1],16)
    duplicate = owner_port_duplicate(rows.pop(0) if rows else "") if traced_owner_dup else None
    port = transfer("write")
    if duplicate is not None and duplicate != port:
        raise ValueError("checkpoint query used a different owner socket")
    if transfer("read") != port:
        raise ValueError("protected reply on a different descriptor")
    if early_query and "dispatcher_tid" not in result:
        timer = result["timer_fd"]
        if not rows or not re.fullmatch(rf"read\({timer:#x}, BUF, 0x8\)\s+= 0x8",rows.pop(0)):
            raise ValueError("notification timer did not follow protected exchange")
    public = result["public_fd"] if "dispatcher_tid" in result else transfer("write")
    if min(port,public)<=2 or len({port,public,result["timer_fd"]})!=3:
        raise ValueError("ambiguous public checkpoint transfer")
    measured = "checkpoint_seconds" in report
    path = session/("completed-response.json" if local else "pending-response.json")
    if measured:
        path = session/"worker-transport.json"
    obs = json.loads(path.read_bytes())
    if obs["pid"]!=ticket["client_pid"] or obs["tid"]!=result["worker_tid"]:
        raise ValueError("different local worker")
    timing = {}
    if early_query:
        timing["protected_query_after_cutoff_ns"] = ticket["sampled_ns"]-ready["deadline_ns"]
        timing["reply_supply_started_after_cutoff_ns"] = ticket["supplied_ns"]-ready["deadline_ns"]
        cutoff_fd = result["cutoff_timer_fd"]
        if cutoff_fd in (port,public,result["timer_fd"],obs["transport_fd"]):
            raise ValueError("ambiguous cutoff timer descriptor")
        witness = session/"notification-entry.json"
        if witness.is_file():
            entry = json.loads(witness.read_bytes())
            if (entry["client_pid"] != ticket["client_pid"] or entry["timer_fd"] != result["timer_fd"]
                    or type(entry["seen_ns"]) is not int or not ticket["supplied_ns"]<=entry["seen_ns"]<result["target_ns"]):
                raise ValueError("inconsistent notification timer entry")
            timing["joint_reply_received_by_ns"] = entry["seen_ns"]
            timing["minimum_reply_margin_ns"] = result["target_ns"]-entry["seen_ns"]
    if measured and (session/"completed-response.json").is_file():
        closed = json.loads((session/"completed-response.json").read_bytes())
        if (any(closed[k]!=obs[k] for k in ("pid","tid","transport_fd"))
                or not ready["start_ns"]<=closed["seen_ns"]<ready["deadline_ns"]):
            raise ValueError("different completed worker or completion witness time")
        timing["cover_socket_closed_by_ns"] = closed["seen_ns"]
    if not measured:
        if local:
            if not ready["start_ns"]<=obs["seen_ns"]<ready["deadline_ns"]:
                raise ValueError("inconsistent worker completion observation")
            timing["cover_socket_closed_by_ns"] = obs["seen_ns"]
        else:
            if obs["notification_fd"]!=public or obs["seen_ns"]<ticket["supplied_ns"]:
                raise ValueError("inconsistent pending worker observation")
            timing["cover_response_still_pending_seen_ns"] = obs["seen_ns"]
    fd = obs["transport_fd"]
    if (fd <= 2 or fd in (public,result["timer_fd"]) or (not measured and not local and fd==port)
            or any(sum(bool(re.fullmatch(rf"close\({n}\)\s+= 0",r)) for r in rows)!=1 for n in (port,public))):
        raise ValueError("inconsistent local port descriptors or closure")
    sizes = report["observed_payload_bytes"]
    result["cover_transport"] = dict(bit=ticket["bit"],local_receipt_bit=local,supplied_ns=ticket["supplied_ns"],
        **timing,
        worker_returns=check_worker(session,obs["transport_fd"],sizes["request"],sizes["response"],sizes["receipt"],
                                    traced_exit=ready.get("joined_handoff")=="direct-slot-v1",
                                    candidate_cue=candidate_cue,traced_owner_dup=traced_owner_dup))
    if (session/"ticket-endpoint.json").is_file():
        result["cover_transport"]["ticket_fd"] = port
    return [r for r in rows if not re.fullmatch(r"write\(0x2, BUF, 0x[0-9a-f]+\)\s+= 0x[0-9a-f]+",r)]
