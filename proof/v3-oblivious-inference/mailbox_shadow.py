"""Own a genuine fixture's prestarted mailbox worker on the trusted client."""
import argparse
from contextlib import ExitStack
import hashlib
import json
import os
import select
from pathlib import Path
import socket
import struct
import time

from addressed_reference import WEIGHTS, digest
from mailbox_placement import launch_worker, ready_worker, select_worker_pin
from public_grant import PublicGrant, policy
from standby_worker import DISPATCH_WORKER
from trusted_mailbox_epoch import FIXED_STACK_WORKER, WORKER, retirement, start_encoder


# The genuine reservation always evaluates this public prompt. Both enrolled
# encoders are checked against the complete wire record by the native replay.
def public_hello_request():
    ids = (151644, 872, 198, 14990, 151645, 198, 151644, 77091, 198, 151667, 271, 151668, 271)
    prefix = b"V3Q1" + struct.pack(">I", len(ids)) + struct.pack(f">{len(ids)}I", *ids)
    return prefix.ljust(1052, b"\0")


def shadow_record(mailbox, exit_fd):
    # Only this worker endpoint can enqueue a record and only this owner
    # reads it. Exit can coincide with an already queued datagram.
    mailbox.setblocking(False)
    while True:
        readable, _, _ = select.select([mailbox, exit_fd], [], [])
        try:
            record = mailbox.recv(17)
        except BlockingIOError:
            if exit_fd in readable:
                return None
            continue
        if len(record) != 16 or record[:4] != b"V3A1":
            raise ValueError("invalid shadow record")
        return record


def shadow_envelope(encoder, exit_fd, prompt):
    with ExitStack() as stack:
        encoding = start_encoder(stack, encoder, prompt)
        encoder_exit = os.pidfd_open(encoding.pid)
        stack.callback(os.close, encoder_exit)
        readable, _, _ = select.select([exit_fd, encoder_exit], [], [])
        if exit_fd in readable or encoding.wait() != 0:
            return None
        body = encoding.stdout.read(1053)
        return body if len(body) == 1052 else None


def await_grant(mailbox, grant_fd, exit_fd, encoder, public_body, events):
    readable, _, _ = select.select([grant_fd, exit_fd], [], [])
    if exit_fd in readable:
        return
    command = os.read(grant_fd, 1)
    if command not in (b"", b"\x00", b"\x01"):
        raise ValueError("invalid public grant")
    events["host_granted"] = command == b"\x01"
    events["host_decision_ns"] = time.monotonic_ns()
    if not events["host_granted"]:
        return
    body = public_body if public_body is not None else shadow_envelope(encoder, exit_fd, lambda: b"hello")
    if body is None:
        return
    action = PublicGrant(policy("grant", 0))
    mailbox.setblocking(False)
    try:
        action.admit(mailbox, body)
    except OSError:
        pass  # The collector can retire the worker between the grant and the send.
    else:
        if shadow_record(mailbox, exit_fd) is not None:
            events["record_seen_ns"] = time.monotonic_ns()
    events["public_grant"] = action.record()


def run(worker, weights, encoder, grant_fd, retire_fd, output, *, require_confirmation=False, prepared_hello=False):
    worker_pin = select_worker_pin(worker, (WORKER, FIXED_STACK_WORKER))
    if digest(encoder) != DISPATCH_WORKER:
        raise ValueError("unexpected shadow encoder")
    events = dict(worker_sha256=worker_pin, weights_sha256=WEIGHTS, encoder_sha256=DISPATCH_WORKER)
    public_body = public_hello_request() if prepared_hello else None
    if public_body is not None:
        events["prepared_public_request_sha256"] = hashlib.sha256(public_body).hexdigest()
    with ExitStack() as stack:
        mailbox, child_end = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
        stack.enter_context(mailbox)
        stack.enter_context(child_end)
        worker_proc = stack.enter_context(launch_worker(worker, weights, child_end, worker_pin))
        stack.callback(worker_proc.kill)
        child_end.close()
        exit_fd = stack.enter_context(ready_worker(worker_proc, mailbox, events)).fileno()
        with retirement(worker_proc, retire_fd, events, require_confirmation=require_confirmation,
                        worker_pidfd=exit_fd):
            events["ready_ns"] = time.monotonic_ns()
            os.write(1, b"R")
            await_grant(mailbox, grant_fd, exit_fd, encoder, public_body, events)
    output.write_text(json.dumps(events, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("worker", "weights", "encoder", "output"):
        parser.add_argument(name, type=Path)
    parser.add_argument("grant_fd", type=int)
    parser.add_argument("retire_fd", type=int)
    parser.add_argument("--require-confirmation", action="store_true")
    parser.add_argument("--prepared-hello", action="store_true", help="reserve the public worker request before startup")
    args = parser.parse_args()
    run(args.worker, args.weights, args.encoder, args.grant_fd, args.retire_fd, args.output, require_confirmation=args.require_confirmation,
        prepared_hello=args.prepared_hello)
