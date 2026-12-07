"""Bind the traced client's public TCP sends to a preloaded dispatcher epoch."""
import argparse
import json
import os
from pathlib import Path
import re
import select

from addressed_reference import digest
from replay_session import read_frames
from trusted_mailbox_epoch import CONTIGUOUS_CLIENT


def sample(pid, folder):
    proc = Path("/proc") / str(pid)
    with os.fdopen(os.pidfd_open(pid), "rb", buffering=0) as handle:
        if digest(proc / "exe") != CONTIGUOUS_CLIENT:
            raise ValueError("unexpected client executable")
        env = dict(row.split(b"=", 1) for row in (proc / "environ").read_bytes().split(b"\0") if row)
        role = env[b"V3_TRUSTED_CLIENT_ROLE"].decode()
        if role not in ("genuine", "cover"):
            raise ValueError("unexpected client role")
        tids = sorted(int(path.name) for path in (proc / "task").iterdir())
        if select.select([handle], [], [], 0)[0] or pid not in tids:
            raise ValueError("client exited before the thread sample")
        record = dict(client_sha256=CONTIGUOUS_CLIENT, role=role,
                      deadline_ns=int(env[b"V3_CHECKPOINT_MONOTONIC_NS"]), leader=pid, threads=tids)
        with (folder / "client-threads.json").open("x") as output:
            output.write(json.dumps(record, indent=2) + "\n")


def check_calls(calls, bodies):
    if len(calls) != len(bodies):
        raise ValueError("different number of traced writes")
    fds = set()
    for call, body in zip(calls, bodies):
        match = re.fullmatch(r'sendto\((\d+), "((?:\\x[0-9a-f]{2})+)", (\d+), MSG_NOSIGNAL, NULL, 0\) = (\d+)', call)
        if (not match or int(match[3]) != len(body) or int(match[4]) != len(body) or
                match[2] != "".join(f"\\x{byte:02x}" for byte in body)):
            raise ValueError("incomplete or different authenticated TCP write")
        fds.add(int(match[1]))
    fd, = fds
    return fd


def check(folder, role):
    record = json.loads((folder / "client-threads.json").read_bytes())
    report = json.loads((folder / ("owner.json" if role == "cover" else "summary.json")).read_bytes())
    transport = json.loads((folder / "transport.json").read_bytes())
    tids = record["threads"]
    leader = record["leader"]
    if (type(leader) is not int or leader not in tids or
            any(type(tid) is not int or tid <= 0 for tid in tids) or tids != sorted(set(tids)) or
            record["client_sha256"] != CONTIGUOUS_CLIENT or report["client_sha256"] != CONTIGUOUS_CLIENT or
            record["deadline_ns"] != report["deadline_ns"] or record["role"] != role or report["trusted_role"] != role):
        raise ValueError("different enrolled client, epoch or thread identities")
    frames = read_frames((folder / "public-frames.bin").read_bytes())
    frame = len(frames["request"]).to_bytes(4, "big") + frames["request"]
    observation = json.loads((folder / "request-send.json").read_bytes())
    sender = observation["sender"]
    if type(sender) is not int or sender == leader or sender not in tids:
        raise ValueError("request sender outside the observed worker threads")
    main = observation["main_calls"]
    if len(main) != 5:
        raise ValueError("different main-thread handshake and target trace")
    target_call = re.fullmatch(r"clock_nanosleep\(CLOCK_MONOTONIC, TIMER_ABSTIME, "
                               r"\{tv_sec=(\d+), tv_nsec=(\d{1,9})\}, NULL\) = 0", main[-1])
    if not target_call:
        raise ValueError("different absolute request wait")
    challenge, first, receipt = (frames[k] for k in ("challenge", "first", "receipt"))
    def header(body):
        return len(body).to_bytes(4, "big")
    main_fd = check_calls(main[:-1], [header(challenge), challenge, header(first), first])
    sender_fd = check_calls(observation["sender_calls"], [frame, header(receipt), receipt])
    if main_fd != sender_fd:
        raise ValueError("different descriptors for handshake and request")
    target = int(target_call[1]) * 10**9 + int(target_call[2])
    if not transport["first_forwarded_ns"] <= target - 10**9 <= target <= transport["request_forwarded_ns"]:
        raise ValueError("request wait outside its public interval")
    return dict(target_to_forwarded_request_ns=transport["request_forwarded_ns"]-target)


def extract(folder, trace_folder):
    record = json.loads((folder / "client-threads.json").read_bytes())
    def calls(tid):
        return (trace_folder / f"socket.{tid}").read_text().splitlines()
    senders = [tid for tid in record["threads"] if any(
        line.endswith("1085, MSG_NOSIGNAL, NULL, 0) = 1085") for line in calls(tid))]
    sender, = senders
    record = dict(sender=sender, main_calls=calls(record["leader"]), sender_calls=calls(sender))
    (folder / "request-send.json").write_text(json.dumps(record, indent=2)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    cmd = parser.add_subparsers(dest="command", required=True)
    observe = cmd.add_parser("sample")
    observe.add_argument("pid", type=int)
    observe.add_argument("folder", type=Path)
    collect = cmd.add_parser("extract")
    collect.add_argument("folder", type=Path)
    collect.add_argument("trace_folder", type=Path)
    args = parser.parse_args()
    if args.command == "sample":
        sample(args.pid, args.folder)
    else:
        extract(args.folder, args.trace_folder)
