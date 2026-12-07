"""Fixture relay for the mailbox client. Accept only public frame and retirement descriptors."""
import argparse
from concurrent.futures import Future, ThreadPoolExecutor
from contextlib import ExitStack, contextmanager
import json
import os
from pathlib import Path
import signal
import socket
import time

from mailbox_placement import WORKER_CPU
from public_grant import GrantStopped, PublicGrant, policy
from replay_session import NAMES, WIDTHS
from scheduled_retirement import OFFSET_NS, simulator_acceptances


def read_exact(peer, size, *, allow_empty_eof=False):
    body = bytearray()
    while len(body) < size:
        part = peer.recv(size-len(body))
        if not part:
            if allow_empty_eof and not body:
                return None
            raise EOFError("incomplete public frame")
        body.extend(part)
    return body


def forward_grant(fd, times, observation):
    def write(command_fd, _events):
        times["grant_write_ns"] = time.monotonic_ns()
        if os.write(command_fd, b"\x01") != 1:
            raise ValueError("incomplete public work grant")

    observation.run(fd, times, write)


def retirement_commands(transport):
    """Project the simulator's cleanup trigger from the current public prefix."""
    event = transport.get("retire_return")
    if event is None:
        return []
    observed = event["observed_ns"]
    eof = transport["public_eof_ns"]
    issued = transport["retire_write_ns"]
    if (any(type(t) is not int or t <= 0 for t in (eof, issued, observed)) or
            not eof + OFFSET_NS <= issued <= observed):
        raise ValueError("invalid public retirement return time")
    fields = {"kind", "observed_ns"}
    if event["kind"] == "retirement_write_error":
        fields.add("errno")
        if type(event["errno"]) is not int or event["errno"] <= 0:
            raise ValueError("invalid retirement write errno")
    elif event["kind"] not in ("retirement_accepted", "retirement_zero_write"):
        raise ValueError("unknown public retirement return")
    if set(event) != fields:
        raise ValueError("unexpected retirement observation fields")
    return simulator_acceptances([event])


def check_completed_retirement(transport, *, require_return=False, supervisor=None, require_confirmation=False):
    # Earlier fixtures recorded only the pre-write sample.
    if require_return or "retire_return" in transport:
        if not retirement_commands(transport):
            raise ValueError("missing accepted retirement command")
    confirmed = "confirm_write_ns" in transport or "confirm_return" in transport
    if supervisor is not None and ("retirement_prepare_seen_ns" in supervisor) != confirmed:
        raise ValueError("collector and supervisor used different retirement protocols")
    if require_confirmation and not confirmed:
        raise ValueError("missing retirement confirmation")
    if confirmed:
        if not retirement_commands(transport):
            raise ValueError("confirmation without observed retirement acceptance")
        confirm = transport["confirm_return"]
        if (set(confirm) != {"kind", "observed_ns"} or confirm["kind"] != "retirement_accepted"
                or type(confirm["observed_ns"]) is not int or type(transport["confirm_write_ns"]) is not int
                or not transport["retire_return"]["observed_ns"] <= transport["confirm_write_ns"] <= confirm["observed_ns"]):
            raise ValueError("missing or unordered retirement confirmation")
        if supervisor is not None:
            entry = supervisor["retirement_entry_ns"]
            if not (transport["retire_write_ns"] <= supervisor["retirement_prepare_seen_ns"] <= entry
                    and transport["confirm_write_ns"] <= entry <= supervisor["retirement_command_ns"]):
                raise ValueError("supervisor signaled before retirement confirmation")


def write_retirement(fd, byte, times, issue, result):
    times[issue] = time.monotonic_ns()
    try:
        count = os.write(fd, byte)
    except OSError as error:
        times[result] = dict(kind="retirement_write_error", observed_ns=time.monotonic_ns(),
                             errno=error.errno)
        raise
    kind = "retirement_accepted" if count == 1 else "retirement_zero_write"
    times[result] = dict(kind=kind, observed_ns=time.monotonic_ns())
    if count != 1:
        raise ValueError("incomplete retirement write")


@contextmanager
def retire_after_eof(command, times):
    anchor = Future()

    def wait_for_eof():
        eof = anchor.result()
        if eof is None:
            return
        target = eof + OFFSET_NS
        while (remaining := target - time.monotonic_ns()) > 0:
            time.sleep(remaining / 1e9)
        # Record the public trigger before the supervisor may signal its
        # worker. Its first read can complete while the writer is descheduled.
        write_retirement(command, b"\x03", times, "retire_write_ns", "retire_return")
        write_retirement(command, b"\x02", times, "confirm_write_ns", "confirm_return")

    with ThreadPoolExecutor(max_workers=1) as executor:
        retirement = executor.submit(wait_for_eof)
        try:
            yield anchor
        finally:
            if not anchor.done():
                anchor.set_result(None)
            retirement.result()


def capture(listener, relay_address, command, folder, grant_fd=None, *, choose_grant=None, relay_pidfd=None, allow_pre_request_eof=False):
    times = {}
    if WORKER_CPU in os.environ:
        placement = dict(allowed_cpus=sorted(os.sched_getaffinity(0)), observed_ns=time.monotonic_ns())
        (folder / "collector-placement.json").write_text(json.dumps(placement, indent=2) + "\n")
    grant_prefix = [] if grant_fd is not None and choose_grant is not None else None
    with ExitStack() as stack:
        client = stack.enter_context(listener.accept()[0])
        relay = stack.enter_context(socket.create_connection(relay_address, timeout=300))
        client.settimeout(300)
        # Keep the observed prefix on a deliberate stop or a transport failure.
        def save_transport():
            (folder / "transport.json").write_text(json.dumps(times, indent=2) + "\n")

        stack.callback(save_transport)
        retirement = stack.enter_context(retire_after_eof(command, times))
        with (folder / "public-frames.bin").open("xb") as stream:
            for i, (name, (lo, hi)) in enumerate(zip(NAMES, WIDTHS)):
                source, destination = (relay, client) if i % 2 else (client, relay)
                header = read_exact(source, 4, allow_empty_eof=allow_pre_request_eof and name == "request")
                if header is None:
                    break
                size = int.from_bytes(header, "big")
                if not lo <= size <= hi:
                    raise ValueError(f"different {name} width")
                frame = header + read_exact(source, size)
                stream.write(frame)
                destination.sendall(frame)
                times[name + "_forwarded_ns"] = time.monotonic_ns()
                if grant_prefix is not None:
                    grant_prefix.append((name, bytes(frame), times[name + "_forwarded_ns"]))
                if name == "request" and grant_fd is not None:
                    # The host chooses after observing the forwarded request.
                    # Give the policy a snapshot so it cannot edit the observer log.
                    plan = policy("grant", 0) if grant_prefix is None else choose_grant(tuple(grant_prefix))
                    grant_prefix = None
                    observation = PublicGrant(plan)
                    def save_observation():
                        (folder / "relay-grant.json").write_text(
                            json.dumps(observation.record(), indent=2) + "\n")

                    stack.callback(save_observation)
                    try:
                        forward_grant(grant_fd, times, observation)
                    except GrantStopped:
                        if relay_pidfd is not None:
                            # The launcher supplies a stable handle for this epoch's
                            # relay. Its actual exit is observed separately.
                            times["relay_stop_issue_ns"] = time.monotonic_ns()
                            signal.pidfd_send_signal(relay_pidfd, signal.SIGKILL)
                            times["relay_stop_accepted_ns"] = time.monotonic_ns()
                        return
            else:
                if client.recv(1):
                    raise ValueError("trailing public frame")
            times["public_eof_ns"] = time.monotonic_ns()
            retirement.set_result(times["public_eof_ns"])
        relay.shutdown(socket.SHUT_WR)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("listener_fd", type=int)
    parser.add_argument("relay_host")
    parser.add_argument("relay_port", type=int)
    parser.add_argument("retire_fd", type=int)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--grant-fd", type=int)
    parser.add_argument("--grant-action", choices=("grant", "stop"), default="grant")
    parser.add_argument("--grant-delay-ms", type=int, default=0)
    parser.add_argument("--relay-pidfd", type=int, help="owned one-epoch relay to retire on public stop")
    parser.add_argument("--allow-pre-request-eof", action="store_true")
    args = parser.parse_args()
    if args.grant_delay_ms < 0 or (args.grant_fd is None and
                                   (args.grant_delay_ms or args.grant_action != "grant")):
        parser.error("grant policy requires a nonnegative delay and an enrolled grant descriptor")
    if args.relay_pidfd is not None and args.grant_fd is None:
        parser.error("--relay-pidfd requires an enrolled public grant")
    with socket.socket(fileno=args.listener_fd) as listener:
        capture(listener, (args.relay_host, args.relay_port), args.retire_fd, args.folder, args.grant_fd,
                choose_grant=lambda history: policy(args.grant_action, args.grant_delay_ms),
                relay_pidfd=args.relay_pidfd, allow_pre_request_eof=args.allow_pre_request_eof)
