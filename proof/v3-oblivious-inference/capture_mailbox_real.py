"""Capture a genuine dispatcher epoch or either shared role with preloaded private input."""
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
from replay_session import read_frames
from notification_receiver import Receiver
from trusted_mailbox_epoch import PLACED_CLIENTS, PREPARED_HELLO_CLIENTS, SHARED_ENCODERS, STACK_LATCH_CLIENT, FIXED_INPUT_CLIENTS, preload_client_input, run_epoch


def capture(client, policy, port, folder, shadow_assets=None, *, preloaded_role=None, observe_sender=False, packet_clock=False, campaign=None):
    if campaign is not None:
        from audit_campaign import reserve
        folder = folder.resolve()
        reserve(campaign, preloaded_role, folder)
    pin = digest(client)
    if pin not in (DISPATCH_REAL, *SHARED_ENCODERS) or digest(policy) != SEPARATE_DEADLINES_POLICY:
        raise ValueError("unexpected genuine dispatcher client or policy")
    if preloaded_role is not None and preloaded_role not in ("cover", "genuine"):
        raise ValueError("unknown preloaded dispatcher role")
    if preloaded_role and (pin not in SHARED_ENCODERS or not shadow_assets):
        raise ValueError("preloaded paired capture requires the shared client and reserved worker assets")
    if pin in FIXED_INPUT_CLIENTS and not preloaded_role:
        raise ValueError("fixed-input client requires a preloaded record")
    folder.mkdir()
    with ExitStack() as stack:
        tmp = stack.enter_context(tempfile.TemporaryDirectory())
        path = Path(tmp) / "notice"
        cpu = int(os.environ["V3_NOTIFICATION_CPU"]) if pin in PLACED_CLIENTS else None
        receiver = None
        if observe_sender or packet_clock:
            receiver = stack.enter_context(Receiver(path,packet_clock,cpu))
        else:
            notice = stack.enter_context(socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM))
            notice.bind(str(path))
            notice.settimeout(240)
        # The parent observes the public reader handshake before loading
        # the prompt or entering either role's worker setup.
        receiver_ready = time.monotonic_ns() if pin in (STACK_LATCH_CLIENT, *FIXED_INPUT_CLIENTS) and receiver and preloaded_role else None
        public_deadline = receiver_ready + 210_000_000_000 if receiver_ready is not None else None
        listener = stack.enter_context(socket.socket())
        listener.bind(("127.0.0.1", 0))
        listener.listen()
        addr = f"127.0.0.1:{listener.getsockname()[1]}"
        def pipe():
            r, w = os.pipe()
            return (stack.enter_context(os.fdopen(r, "rb", buffering=0)),
                    stack.enter_context(os.fdopen(w, "wb", buffering=0)))
        source = None
        prompt = "Привет!".encode()
        if preloaded_role:
            if preloaded_role == "genuine" and (pin in FIXED_INPUT_CLIENTS or receiver_ready is not None):
                source, owner = socket.socketpair()
                stack.enter_context(source)
                stack.enter_context(owner)
                if pin in FIXED_INPUT_CLIENTS:
                    preload_client_input(owner, prompt)
                else:
                    owner.sendall(prompt)
                    owner.shutdown(socket.SHUT_WR)
            else:
                source, writer = pipe()
                if writer.write(prompt) != len(prompt):
                    raise ValueError("incomplete private prompt")
                writer.close()
            input_ready = time.monotonic_ns()
        grant, issue = pipe()
        retirement, retire = pipe()
        descriptors = (listener.fileno(), retire.fileno(), issue.fileno())
        proxy = stack.enter_context(subprocess.Popen([
            sys.executable, "-B", Path(__file__).with_name("capture_mailbox_transport.py"),
            str(listener.fileno()), "127.0.0.1", str(port), str(retire.fileno()), folder,
            "--grant-fd", str(issue.fileno())], pass_fds=descriptors, stdin=subprocess.DEVNULL))
        stack.callback(proxy.kill)
        listener.close()
        retire.close()
        issue.close()
        def record_public_launch(pid, env):
            record = dict(client_pid=pid, deadline_ns=int(env["V3_CHECKPOINT_MONOTONIC_NS"]),
                          address=env["V3_CHECKPOINT_SOCKET"])
            pending = folder / "public-launch.tmp"
            pending.write_text(json.dumps(record, indent=2)+"\n")
            pending.replace(folder / "public-launch.json")

        if preloaded_role == "cover":
            events = dict(input_ready_ns=input_ready)
            if receiver_ready is not None:
                events["receiver_ready_seen_ns"] = receiver_ready
            answers = []
            code = run_epoch(client, policy, addr, path, 210, *shadow_assets, source,
                             retirement.fileno(), answers.append, events, grant_fd=grant.fileno(),
                             record_client_pid=receiver is not None, public_deadline_ns=public_deadline,
                             on_launch=record_public_launch if receiver else None)
            if code or answers != ["Прив".encode()]:
                raise ValueError("unexpected preloaded cover delivery")
            if receiver:
                event = receiver.result(events["client_pid"],events["deadline_ns"])
                events["receiver"] = event
                bit = bytes.fromhex(event["byte"])
            else:
                bit = notice.recv(2)
            if bit != b"\x01" or proxy.wait(timeout=20):
                raise ValueError("unexpected preloaded cover outcome")
            read_frames((folder / "public-frames.bin").read_bytes())
            events.update(json.loads((folder / "transport.json").read_bytes()),
                          answer=answers[0].decode(), notification="01")
            (folder / "owner.json").write_text(json.dumps(events, indent=2) + "\n")
            summary = dict(answer=events["answer"], client_exit=code, receipt_matches_observed_response=True)
            (folder / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
            return
        shadow = None
        if shadow_assets:
            fds = (grant.fileno(), retirement.fileno())
            shadow = stack.enter_context(subprocess.Popen([
                sys.executable, "-B", Path(__file__).with_name("mailbox_shadow.py"), *shadow_assets,
                folder / "shadow.json", *map(str, fds), "--require-confirmation",
                *(["--prepared-hello"] if pin in PREPARED_HELLO_CLIENTS else [])], pass_fds=fds, stdout=subprocess.PIPE))
            # Closing the relay writer unblocks the supervisor on a failed capture.
            stack.callback(proxy.kill)
            grant.close()
            retirement.close()
            if shadow.stdout.read(1) != b"R":
                raise ValueError("shadow reservation failed")
        start = time.monotonic_ns()
        deadline = public_deadline if public_deadline is not None else start + 210_000_000_000
        env = dict(os.environ, V3_CHECKPOINT_MONOTONIC_NS=str(deadline), V3_CHECKPOINT_SOCKET=str(path))
        if pin in SHARED_ENCODERS:
            env["V3_TRUSTED_CLIENT_ROLE"] = "genuine"
        child = stack.enter_context(subprocess.Popen([client, policy, addr, "2"], env=env,
                                                     stdin=source if source is not None else subprocess.PIPE,
                                                     stdout=subprocess.PIPE))
        stack.callback(child.kill)
        if receiver:
            record_public_launch(child.pid, env)
        if source is None:
            child.stdin.write(prompt)
            child.stdin.close()
            child.stdin = None
        if receiver:
            event = receiver.result(child.pid,deadline)
            bit, observed = bytes.fromhex(event["byte"]), event["returned_ns"]
        else:
            bit = notice.recv(2)
            observed = time.monotonic_ns()
        answer, _ = child.communicate(timeout=20)
        joined = time.monotonic_ns()
        if proxy.wait(timeout=20):
            raise ValueError("collector failed")
        if shadow is not None:
            if shadow.wait(timeout=20):
                raise ValueError("shadow execution failed")
        elif grant.read(2) != b"\x01" or retirement.read(3) != b"\x03\x02":
            raise ValueError("collector failed or control bytes differed")
        if child.returncode or bit != b"\x01" or answer != "Прив".encode():
            raise ValueError("unexpected genuine recipient outcome")
    read_frames((folder / "public-frames.bin").read_bytes())
    report = dict(client_sha256=pin, policy_sha256=SEPARATE_DEADLINES_POLICY,
                  start_ns=start, deadline_ns=deadline, observed_ns=observed, joined_ns=joined,
                  notification=bit.hex(), answer=answer.decode(), client_exit=child.returncode,
                  receipt_matches_observed_response=True)
    if receiver:
        report.update(receiver=event,client_pid=child.pid)
    if receiver_ready is not None:
        report["receiver_ready_seen_ns"] = receiver_ready
    if preloaded_role:
        report["input_ready_ns"] = input_ready
    if pin in SHARED_ENCODERS:
        report["trusted_role"] = "genuine"
    (folder / "summary.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("port", type=int)
    parser.add_argument("folder", type=Path)
    parser.add_argument("client", type=Path)
    parser.add_argument("policy", type=Path)
    parser.add_argument("--shadow-assets", nargs=3, type=Path, metavar=("WORKER", "WEIGHTS", "ENCODER"))
    parser.add_argument("--preloaded-role", choices=("cover", "genuine"))
    parser.add_argument("--observe-sender", action="store_true")
    parser.add_argument("--packet-clock", action="store_true")
    parser.add_argument("--campaign", type=Path, help="reserve a slot in an initialized fixed-budget audit")
    args = parser.parse_args()
    capture(args.client, args.policy, args.port, args.folder, args.shadow_assets, preloaded_role=args.preloaded_role, observe_sender=args.observe_sender, packet_clock=args.packet_clock, campaign=args.campaign)
