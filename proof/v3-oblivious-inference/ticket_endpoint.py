"""Bind the child stdin observed at enrollment to the local-ticket socketpair."""
import os
import socket
import stat


def identity(st):
    if not stat.S_ISSOCK(st.st_mode):
        raise ValueError("ticket endpoint is not a socket")
    return [st.st_dev, st.st_ino]


def observe(pid, process_inode, child_end, peer, notification):
    sockets = (child_end, peer, notification)
    return dict(pid=pid, process_inode=process_inode,
                child_stdin=identity(os.stat(f"/proc/{pid}/fd/0")),
                endpoints=[identity(os.fstat(sock.fileno())) for sock in sockets],
                families=[sock.getsockopt(socket.SOL_SOCKET, socket.SO_DOMAIN) for sock in sockets],
                types=[sock.getsockopt(socket.SOL_SOCKET, socket.SO_TYPE) for sock in sockets])


def check(row, pid, process_inode):
    if (set(row) != {"pid","process_inode","child_stdin","endpoints","families","types"}
            or type(row["pid"]) is not int or row["pid"] != pid
            or type(row["process_inode"]) is not int or not 0 < row["process_inode"] == process_inode
            or row["families"] != [socket.AF_UNIX]*3
            or row["types"] != [socket.SOCK_STREAM,socket.SOCK_STREAM,socket.SOCK_DGRAM]
            or not all(type(n) is int for n in row["families"]+row["types"])):
        raise ValueError("different enrolled process or ticket socket types")
    endpoints = row["endpoints"]
    if (not isinstance(endpoints,list) or len(endpoints)!=3
            or any(not isinstance(pair,list) or len(pair)!=2
                   or any(type(v) is not int for v in pair) or pair[0]<0 or pair[1]<=0
                   for pair in [row["child_stdin"],*endpoints])
            or len(set(map(tuple,endpoints)))!=3 or row["child_stdin"]!=endpoints[0]):
        raise ValueError("child stdin differs from the distinct ticket stream endpoint")
    return dict(inherited_stream_inode=endpoints[0][1], ticket_peer_inode=endpoints[1][1],
                notification_receiver_inode=endpoints[2][1])


def recorded_writes(run):
    """The cover capture traces write on all tasks, with raw buffers."""
    import json
    import re
    from dispatcher_sends import collect, WORD
    from development_profiles import DISPATCH_COVER
    report = json.loads((run/"session/summary.json").read_bytes())
    if report["client_sha256"] != DISPATCH_COVER:
        raise ValueError("cover write tracing required")
    tasks = collect(run, report["checkpoint_client_pid"])
    pattern = re.compile(rf"write\(({WORD}), {WORD}, ({WORD})\)\s+= ({WORD})")
    result = {}
    for tid in tasks:
        calls = []
        for line in (run/f"checkpoint.timer.{tid}").read_text().splitlines():
            if line.startswith(("write(", "<... write ")):
                m = pattern.fullmatch(line)
                if not m:
                    raise ValueError("incomplete or unsuccessful write in ticket-only capture")
                calls.append([int(x,0) for x in m.groups()])
        result[tid] = calls
    return result


def check_writes(tasks, pid, dispatch, port):
    worker, sender = dispatch["worker_tid"], dispatch["dispatcher_tid"]
    expected = {str(pid): [[port,1,1]], str(worker): [], str(sender): []}
    if (tasks != expected or len(expected)!=3 or
            any(type(n) is not int for call in tasks[str(pid)] for n in call)):
        raise ValueError("different client writes in ticket-only capture")
    return dict(coordinator_tid=pid,ticket_fd=port,recorded_client_writes=1)


def check_stream(row, ticket, checkpoint, dispatch):
    if (set(row) != {"bit", "observed_ns", "pid", "inode", "eof_ns"}
            or any(type(value) is not int for value in row.values())
            or row["bit"] != ticket["local_receipt"]
            or row["pid"] != checkpoint["sender_pid"]
            or row["inode"] != checkpoint["enrolled_inode"]
            or row["inode"] != checkpoint["sender_inode"]
            or not checkpoint["deadline_ns"] <= row["observed_ns"] <= ticket["sampled_ns"]
            or not ticket["sampled_ns"] <= ticket["supplied_ns"] <= checkpoint["observed_ns"] <= row["eof_ns"]):
        raise ValueError("inconsistent credentialed local ticket stream")
    return dict(observed_before_dispatch_target=row["observed_ns"] < dispatch["target_ns"],
                target_minus_receipt_ns=dispatch["target_ns"] - row["observed_ns"])


if __name__ == "__main__":
    import argparse
    import json
    from pathlib import Path
    cli=argparse.ArgumentParser(description="Extract the client writes from a raw dispatcher cover run.")
    cli.add_argument("run",type=Path)
    print(json.dumps(recorded_writes(cli.parse_args().run),indent=2))
