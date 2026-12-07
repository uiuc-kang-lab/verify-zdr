"""Drive the mailbox collector with a TCP EOF after each prefix of a recorded request."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import json
import os
from pathlib import Path
import socket
import select
import sys
import time
import tempfile

from capture_mailbox_transport import capture, read_exact
from public_grant import check, policy
from replay_session import packets, read_frames


def listener(stack):
    sock = stack.enter_context(socket.socket())
    sock.bind(("127.0.0.1", 0))
    sock.listen(1)
    sock.settimeout(5)
    return sock


def observe_pending_body(decisions, grant, peer, body_size):
    # Wait for positive evidence that the collector consumed all but the final
    # body byte. It cannot advance while our client retains that byte.
    until = time.monotonic() + 5
    while time.monotonic() < until:
        for frame in sys._current_frames().values():
            while frame is not None:
                if frame.f_code is read_exact.__code__:
                    local = frame.f_locals
                    if local.get("size") == body_size and len(local.get("body", b"")) == body_size - 1:
                        assert not decisions
                        assert not select.select([grant, peer], [], [], 0)[0]
                        return
                frame = frame.f_back
        time.sleep(0.001)
    raise RuntimeError("collector never reached the pending final byte")


def exercise(pool, inbound, outbound, frames, cut, *, pause=False):
    with ExitStack() as stack:
        folder = Path(stack.enter_context(tempfile.TemporaryDirectory()))
        reader, writer = os.pipe()
        grant = stack.enter_context(os.fdopen(reader, "rb", buffering=0))
        command = stack.enter_context(os.fdopen(writer, "wb", buffering=0))
        decisions = []

        def choose(prefix):
            decisions.append(prefix)
            return policy("grant", 0)

        task = pool.submit(capture, inbound, outbound.getsockname(), -1, folder, command.fileno(),
                           choose_grant=choose)
        client = stack.enter_context(socket.create_connection(inbound.getsockname(), timeout=5))
        peer = stack.enter_context(outbound.accept()[0])
        peer.settimeout(5)
        for index, frame in enumerate(frames[:4]):
            sender, receiver = (peer, client) if index % 2 else (client, peer)
            sender.sendall(frame)
            assert read_exact(receiver, len(frame)) == frame

        request = frames[4]
        if pause:
            assert cut == len(request)
            client.sendall(request[:-1])
            observe_pending_body(decisions, grant, peer, len(request) - 4)
            client.sendall(request[-1:])
        else:
            client.sendall(request[:cut])
        client.shutdown(socket.SHUT_WR)
        # Even a complete request ends this control before the response.
        peer.shutdown(socket.SHUT_WR)
        try:
            task.result(timeout=5)
        except EOFError as exc:
            assert str(exc) == "incomplete public frame"
        else:
            raise AssertionError("collector unexpectedly completed the epoch")
        complete = cut == len(request)
        expected = frames[:5 if complete else 4]
        assert (folder / "public-frames.bin").read_bytes() == b"".join(expected)
        if complete:
            assert read_exact(peer, cut) == request
        assert peer.recv(1) == b""
        command.close()
        assert grant.read() == (b"\x01" if complete else b"")
        recorded = folder / "relay-grant.json"
        assert recorded.exists() == complete
        if complete:
            prefix, = decisions
            assert [frame for name, frame, at in prefix] == expected
            assert prefix[-1][0] == "request"
            assert check(json.loads(recorded.read_bytes()), prefix[-1][2])["outcome"] == "accepted"
        else:
            assert not decisions


def run(folder):
    bodies = read_frames((folder / "public-frames.bin").read_bytes())
    frames = [bytes.fromhex(packet["wire_hex"]) for packet in packets(bodies)]
    with ExitStack() as stack:
        inbound, outbound = listener(stack), listener(stack)
        pool = stack.enter_context(ThreadPoolExecutor(max_workers=1))
        for cut in range(len(frames[4]) + 1):
            exercise(pool, inbound, outbound, frames, cut, pause=cut == len(frames[4]))
    print(f"{folder.name}: {len(frames[4])} incomplete prefixes withheld the grant; complete frame granted once")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", nargs="+", type=Path)
    for fixture in parser.parse_args().fixtures:
        run(fixture)
