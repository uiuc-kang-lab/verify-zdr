"""Exercise the enrolled collector at response and receipt EOF on loopback."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import json
import os
from pathlib import Path
import socket
import time
from threading import Event
from unittest.mock import patch
from tempfile import TemporaryDirectory

from capture_mailbox_transport import capture, read_exact
from replay_session import NAMES, read_frames
from public_grant import PublicGrant, collector_response_capacity, collector_response_floor, policy


def listener(stack):
    peer = stack.enter_context(socket.socket())
    peer.bind(("127.0.0.1", 0))
    peer.listen(1)
    peer.settimeout(5)
    return peer


def check_cut(frames, phase, cut):
    wire = {name: len(body).to_bytes(4, "big") + body for name, body in frames.items()}
    with TemporaryDirectory() as directory, ExitStack() as stack:
        folder = Path(directory)
        ingress, upstream = listener(stack), listener(stack)
        command_read, command_write = os.pipe()
        stack.callback(os.close, command_read)
        stack.callback(os.close, command_write)
        pool = stack.enter_context(ThreadPoolExecutor(max_workers=1))
        job = pool.submit(capture, ingress, upstream.getsockname(), command_write, folder)
        client = stack.enter_context(socket.create_connection(ingress.getsockname(), timeout=5))
        service = stack.enter_context(upstream.accept()[0])
        service.settimeout(5)
        archived = bytearray()
        for i, name in enumerate(NAMES):
            source, destination = (service, client) if i % 2 else (client, service)
            frame = wire[name]
            if name == phase:
                source.sendall(frame[:cut])
                source.shutdown(socket.SHUT_WR)
                if cut < len(frame):
                    try:
                        job.result(timeout=5)
                    except EOFError:
                        pass
                    else:
                        raise AssertionError("collector accepted truncated frame")
                    assert destination.recv(1) == b""
                    break
            else:
                source.sendall(frame)
            assert read_exact(destination, len(frame)) == frame
            archived.extend(frame)
        else:
            job.result(timeout=5)
        assert (folder / "public-frames.bin").read_bytes() == archived
        times = json.loads((folder / "transport.json").read_text())
        assert ("response_forwarded_ns" in times) == (phase == "receipt")
        assert ("receipt_forwarded_ns" in times) == (phase == "receipt" and cut == 36)


def check_grant_cut(frames, action):
    # Hold the request callback while a whole response is already queued
    # upstream. The client cannot receive even its header across this cut.
    waiting, resume = Event(), Event()
    command_written, allow_acceptance = Event(), Event()
    # Interpose only at the return of the collector's real pipe write. Keep
    # the original append, frame reader and forwarding calls on the live path.
    original_run = PublicGrant.run
    views = []
    def run_grant(grant, fd, events, write):
        views.append(grant.simulator)
        def held_write(command_fd, record):
            write(command_fd, record)
            command_written.set()
            if not allow_acceptance.wait(5):
                raise TimeoutError("test did not release completed grant write")
        return original_run(grant, fd, events, held_write)

    def choose(_prefix):
        waiting.set()
        assert resume.wait(5)
        return policy(action, 0)

    def framed(name):
        body = frames[name]
        return len(body).to_bytes(4,"big") + body

    with TemporaryDirectory() as directory, ExitStack() as stack:
        folder = Path(directory)
        ingress, upstream = listener(stack), listener(stack)
        pipes = [os.pipe() for _ in range(2)]
        for pair in pipes:
            for fd in pair:
                stack.callback(os.close,fd)
        pool = stack.enter_context(ThreadPoolExecutor(max_workers=2))
        stack.enter_context(patch.object(PublicGrant, "run", run_grant))
        task = pool.submit(capture,ingress,upstream.getsockname(),pipes[0][1],folder,
                           pipes[1][1],choose_grant=choose)
        client = stack.enter_context(socket.create_connection(ingress.getsockname(),timeout=5))
        service = stack.enter_context(upstream.accept()[0])
        service.settimeout(5)
        for i,name in enumerate(NAMES[:5]):
            source,dest = (service,client) if i%2 else (client,service)
            packet = framed(name)
            source.sendall(packet)
            assert read_exact(dest,len(packet)) == packet
        try:
            assert waiting.wait(5)
            service.sendall(framed("response"))
            client.setblocking(False)
            try:
                client.recv(1,socket.MSG_PEEK)
            except BlockingIOError:
                pass
            else:
                raise AssertionError("response available before collector grant")
            cut = time.monotonic_ns()
        finally:
            client.settimeout(5)
            resume.set()
        if action == "grant":
            try:
                assert command_written.wait(5)
                assert os.read(pipes[1][0], 1) == b"\x01"
                assert views[0].events[-1]["kind"] == "grant"
                assert collector_response_capacity(views[0], 50) == 0
                client.setblocking(False)
                try:
                    client.recv(1, socket.MSG_PEEK)
                except BlockingIOError:
                    pass
                else:
                    raise AssertionError("client response visible at pending grant return")
                client.settimeout(5)
                entering = Event()
                def read_response():
                    entering.set()
                    return read_exact(client, 50)
                response = pool.submit(read_response)
                assert entering.wait(5) and not response.done()
            finally:
                client.settimeout(5)
                allow_acceptance.set()
            assert response.result(timeout=5) == framed("response")
            assert collector_response_capacity(views[0], 50) == 50
            client.sendall(framed("receipt"))
            client.shutdown(socket.SHUT_WR)
            assert read_exact(service,36) == framed("receipt")
        else:
            assert client.recv(1) == b""
            assert views[0].outcome == "stop" and collector_response_capacity(views[0], 50) == 0
        task.result(timeout=5)
        trace = json.loads((folder/"transport.json").read_bytes())
        grant = json.loads((folder/"relay-grant.json").read_bytes())
        floor = collector_response_floor(grant,trace["request_forwarded_ns"])
        if action == "grant":
            assert cut <= floor <= trace["response_forwarded_ns"]
        else:
            assert floor is None and "response_forwarded_ns" not in trace


if __name__ == "__main__":
    for role in ("genuine", "cover"):
        path = Path(__file__).parent / f"dispatcher-contiguous-{role}-fixture" / "public-frames.bin"
        frames = read_frames(path.read_bytes())
        for action in ("grant","stop"):
            check_grant_cut(frames, action)
        for cut in range(50):
            check_cut(frames, "response", cut)
        for cut in range(37):
            check_cut(frames, "receipt", cut)
    print("collector matched 100 truncated response and 74 receipt stops and 4 queued-response grant cuts across both fixtures")
