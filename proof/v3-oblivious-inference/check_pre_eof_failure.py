"""Observe the pinned staged client when forwarding stops before its offer."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import json
import os
from pathlib import Path
import select
import socket
import subprocess
import tempfile
from threading import Event
import time
from unittest.mock import patch

import session


def reference_close(writer, deadline):
    with os.fdopen(writer, "wb", buffering=0):
        time.sleep(max(0, deadline-time.monotonic()))


def sample_pair(real_reader, reference_reader, deadline, offset):
    poller = select.poll()
    for stream in (real_reader, reference_reader):
        poller.register(stream, select.POLLIN)
    time.sleep(max(0, deadline+offset-time.monotonic()))
    start = time.monotonic()
    events = dict(poller.poll(0))
    end = time.monotonic()
    masks = [events.get(stream.fileno(), 0) for stream in (real_reader, reference_reader)]
    return dict(requested_offset_ns=round(offset*1e9), start_offset_ns=round((start-deadline)*1e9),
                end_offset_ns=round((end-deadline)*1e9), observed_masks=masks)


def check(client, policy, compare_simulator=False):
    reaping, resume = Event(), Event()
    observed = {}
    enter_output = session.StagedOutput.__enter__
    exit_child = subprocess.Popen.__exit__

    def observe_pipe(output):
        pipe = enter_output(output)
        observed["reader"] = os.fdopen(os.dup(pipe.reader.fileno()), "rb", buffering=0)
        observed["deadline"] = output.deadline
        if compare_simulator:
            reader, writer = os.pipe()
            observed["reference"] = resources.enter_context(os.fdopen(reader, "rb", buffering=0))
            observed["worker"] = pool.submit(reference_close, writer, output.deadline)
        return pipe

    def delayed_reap(child, *exc):
        if child.args[0] == client:
            reaping.set()
            if not resume.wait(8):
                raise TimeoutError("test did not release child cleanup")
        return exit_child(child, *exc)

    with socket.socket() as relay, tempfile.TemporaryDirectory() as tmp, ExitStack() as resources, ThreadPoolExecutor(2) as pool:
        relay.bind(("127.0.0.1", 0))
        relay.listen(1)
        relay.settimeout(8)
        with patch.object(session, "SESSION_SECONDS", 2), patch.object(session.StagedOutput, "__enter__", observe_pipe), \
                patch.object(subprocess.Popen, "__exit__", delayed_reap):
            future = pool.submit(session.observe, client, policy, relay.getsockname()[1],
                                 Path(tmp)/"session", stage_public_eof=True)
            try:
                conn, _ = relay.accept()
                with conn, conn.makefile("rb") as stream:
                    conn.settimeout(3)
                    challenge = stream.read(36)
                    if len(challenge) != 36 or challenge[:4] != (32).to_bytes(4, "big"):
                        raise ValueError("missing framed challenge")
                if not reaping.wait(3):
                    raise ValueError("capture did not reach subprocess cleanup")
                reader = observed["reader"]
                poller = select.poll()
                poller.register(reader, select.POLLIN)
                if poller.poll(10):
                    raise ValueError("recipient became ready before session deadline")
                still_open = time.monotonic()
                deadline = observed["deadline"]
                if compare_simulator:
                    cuts = [sample_pair(reader, observed["reference"], deadline, -0.5)]
                if poller.poll(4_000) != [(reader.fileno(), select.POLLHUP)]:
                    raise ValueError("expected empty recipient hangup during cleanup")
                closed = time.monotonic()
                if compare_simulator:
                    cuts.append(sample_pair(reader, observed["reference"], deadline, 0.25))
                    observed["worker"].result(timeout=4)
                    if cuts[0]["end_offset_ns"] >= 0 or any(c["observed_masks"][i] not in (0,select.POLLHUP)
                            for c in cuts for i in (0,1)) or observed["reference"].read():
                        raise ValueError("invalid paired recipient observation")
                if not still_open < deadline <= closed or reader.read() or future.done():
                    raise ValueError("recipient closed outside the observed failure interval")
            finally:
                resume.set()
                if "reader" in observed:
                    observed["reader"].close()
            try:
                future.result(timeout=8)
            except ValueError as exc:
                if str(exc) != "connection closed before completing the public client session":
                    raise
            else:
                raise ValueError("interrupted forwarding returned success")
    return dict(client_sha256=session.native.sha(client), policy_sha256=session.native.sha(policy),
                public_timeout_seconds=2, challenge_bytes=len(challenge), cut="relay closed before offer",
                recipient_bytes=0, empty_open_before_deadline_ns=round((deadline-still_open)*1e9),
                hangup_observed_after_deadline_ns=round((closed-deadline)*1e9), child_cleanup_held_at_hangup=True,
                **(dict(paired_recipient_polls=cuts, reference_bytes=0) if compare_simulator else {}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare-simulator", action="store_true")
    parser.add_argument("client", type=Path)
    parser.add_argument("policy", type=Path)
    print(json.dumps(check(**vars(parser.parse_args())), indent=2))
