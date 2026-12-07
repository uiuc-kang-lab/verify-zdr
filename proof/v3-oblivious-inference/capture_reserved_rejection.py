"""Capture a preloaded input rejection with a reserved Qwen worker in both dispatcher arms."""
import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import time

from addressed_reference import digest
from development_profiles import DISPATCH_REAL, SEPARATE_DEADLINES_POLICY
from trusted_mailbox_epoch import PREPARED_HELLO_CLIENTS, PREPARED_CLIENT, EARLY_CUTOFF_CLIENT, FIXED_INPUT_CLIENTS, SHARED_ENCODERS, preload_client_input, run_epoch


def pipe(stack):
    r, w = os.pipe()
    return (stack.enter_context(os.fdopen(r, "rb", buffering=0)),
            stack.enter_context(os.fdopen(w, "wb", buffering=0)))


def capture(client, policy, port, folder, worker, weights, encoder, role=None, *, malformed=False, cutoff_prompt=None):
    pin = digest(client)
    if (pin in SHARED_ENCODERS) != (role in ("cover", "genuine")):
        raise ValueError("shared client requires an explicit trusted role")
    if pin not in (DISPATCH_REAL, PREPARED_CLIENT, *SHARED_ENCODERS) or digest(policy) != SEPARATE_DEADLINES_POLICY:
        raise ValueError("unexpected dispatcher client or policy")
    data = b"\xff" if malformed else bytes(range(256)) * 4
    seconds = 210
    if cutoff_prompt is not None:
        data = cutoff_prompt.encode("utf-8")
        if malformed or pin not in FIXED_INPUT_CLIENTS or len(data)>64:
            raise ValueError("cutoff control requires a bounded UTF-8 prompt and the fixed-input client")
        seconds = 1
    folder.mkdir()
    events = dict(client_sha256=pin)
    if malformed or cutoff_prompt is not None:
        events["input_hex"] = data.hex()
    with ExitStack() as stack:
        source, writer = pipe(stack)
        if writer.write(data) != len(data):
            raise ValueError("incomplete input preload")
        writer.close()
        events["input_ready_ns"] = time.monotonic_ns()
        grant, issue = pipe(stack)
        retirement, retire = pipe(stack)
        listener = stack.enter_context(socket.socket())
        listener.bind(("127.0.0.1", 0))
        listener.listen()
        addr = f"127.0.0.1:{listener.getsockname()[1]}"
        fds = (listener.fileno(), retire.fileno(), issue.fileno())
        proxy = stack.enter_context(subprocess.Popen([
            sys.executable, "-B", Path(__file__).with_name("capture_mailbox_transport.py"),
            str(listener.fileno()), "127.0.0.1", str(port), str(retire.fileno()), folder,
            "--grant-fd", str(issue.fileno()), "--allow-pre-request-eof"],
            pass_fds=fds, stdin=subprocess.DEVNULL))
        stack.callback(proxy.kill)
        listener.close()
        retire.close()
        issue.close()
        notice_path = Path(stack.enter_context(tempfile.TemporaryDirectory())) / "notice"
        notice = stack.enter_context(socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM))
        notice.bind(str(notice_path))
        answers = []
        if pin == PREPARED_CLIENT or role == "cover":
            code = run_epoch(client, policy, addr, notice_path, seconds, worker, weights, encoder,
                             source, retirement.fileno(), answers.append, events, grant_fd=grant.fileno())
        else:
            fds = (grant.fileno(), retirement.fileno())
            shadow = stack.enter_context(subprocess.Popen([
                sys.executable, "-B", Path(__file__).with_name("mailbox_shadow.py"), worker,
                weights, encoder, folder / "shadow.json", *map(str, fds), "--require-confirmation",
                *(["--prepared-hello"] if pin in PREPARED_HELLO_CLIENTS else [])],
                pass_fds=fds, stdout=subprocess.PIPE))
            stack.callback(proxy.kill)
            grant.close()
            retirement.close()
            if shadow.stdout.read(1) != b"R":
                raise ValueError("genuine reservation failed")
            events["start_ns"] = time.monotonic_ns()
            deadline = events["start_ns"] + seconds * 10**9
            if cutoff_prompt is not None:
                events["deadline_ns"] = deadline
            env = dict(os.environ, V3_CHECKPOINT_SOCKET=str(notice_path),
                       V3_CHECKPOINT_MONOTONIC_NS=str(deadline))
            if pin in SHARED_ENCODERS:
                env["V3_TRUSTED_CLIENT_ROLE"] = role
                events["trusted_role"] = role
            client_input = source
            if pin in FIXED_INPUT_CLIENTS:
                client_input, owner = socket.socketpair()
                stack.enter_context(client_input)
                stack.enter_context(owner)
                preload_client_input(owner, source.read(65))
            result = subprocess.run([client, policy, addr, "2"], stdin=client_input, stdout=subprocess.PIPE,
                                    env=env,
                                    timeout=240)
            code = result.returncode
            if result.stdout or shadow.wait(timeout=20):
                raise ValueError("unexpected private output or shadow failure")
        suffix = source.read()
        skipped = pin == EARLY_CUTOFF_CLIENT and cutoff_prompt is not None and role == "cover"
        expected_suffix = data if skipped else data[65:]
        if proxy.wait(timeout=20) or code != 1 or answers or suffix != expected_suffix:
            raise ValueError("different public or private rejection outcome")
        notice.setblocking(False)
        try:
            notice.recv(2)
        except BlockingIOError:
            pass
        else:
            raise ValueError("unexpected checkpoint notification")
    events.update(json.loads((folder / "transport.json").read_bytes()), client_exit=code,
                  pipe_input_bytes=len(data), pipe_suffix_bytes=len(suffix), answer=None, notification=None)
    (folder / "owner.json").write_text(json.dumps(events, indent=2) + "\n")
    (folder / "summary.json").write_text(json.dumps(dict(client_exit=code, answer=None)) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("port", type=int)
    for name in ("folder", "client", "policy", "worker", "weights", "encoder"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--role", choices=("genuine", "cover"))
    controls = parser.add_mutually_exclusive_group()
    controls.add_argument("--cutoff-prompt",help="use this valid public fixture prompt and a one-second entry cutoff")
    controls.add_argument("--malformed", action="store_true", help="use a one-byte invalid UTF-8 input")
    args = parser.parse_args()
    capture(args.client, args.policy, args.port, args.folder, args.worker, args.weights, args.encoder, args.role, malformed=args.malformed, cutoff_prompt=args.cutoff_prompt)
