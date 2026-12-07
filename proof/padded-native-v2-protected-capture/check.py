"""Exercise the protected observer with a sealed traced Linux fixture child."""
import hashlib
import json
import os
from pathlib import Path
import queue
import runpy
import signal
import socket
import stat
import sys
import tempfile
import threading
import time
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
ARCHIVE = PROOF / "padded-x86-nitro/native-client-session"
ENROLLED = 7
LAUNCH = "fixture-protected-replay"
sys.path[:0] = [str(PROOF / "padded-native-v2-live-events"), str(PROOF / "padded-successor-nitro")]
import collector
import linux
import replay_returns
import capture


def require(condition, message):
    if not condition:
        raise ValueError(message)


def frames():
    return [bytes.fromhex(row["wire_hex"]) for row in
            replay_returns.frames((ARCHIVE / "public-frames.bin").read_bytes())]


def consume(stream, content):
    remaining = bytearray()
    while len(remaining) < len(content):
        part = stream.recv(len(content) - len(remaining))
        if not part:
            raise ValueError("fixture socket ended early")
        remaining.extend(part)
    require(remaining == content, "fixture socket returned different bytes")


def program(port, notifications):
    require(sys.stdin.buffer.read() == b"hello", "fixture stdin changed")
    with socket.create_connection(("127.0.0.1", port), timeout=10) as connection:
        for index, frame in enumerate(frames()):
            if index % 2:
                consume(connection, frame)
            else:
                connection.sendall(frame)
            if index in (3, 6):
                os.write(notifications, b"p" if index == 3 else b"c")
    sys.stdout.buffer.write(b"Hello!")


def supervise(port, prompt, completion):
    binary = Path(sys.executable).read_bytes()
    executable = collector.snapshot("protected-capture-fixture", binary)
    read_fd, write_fd = os.pipe()
    child = os.fork()
    if child == 0:
        try:
            os.close(read_fd)
            os.close(prompt)
            os.close(completion)
            os.set_inheritable(write_fd, True)
            linux.ptrace(linux.TRACEME, 0)
            os.kill(os.getpid(), signal.SIGSTOP)
            os.execve(executable, [sys.executable, "-B", __file__, "program",
                                  str(port), str(write_fd)], {})
        finally:
            os._exit(127)
    os.close(write_fd)
    descriptor = os.pidfd_open(child)
    try:
        linux.begin_exec(child)
        linux.ptrace(linux.CONT, child)
        require(os.read(read_fd, 1) == b"p", "missing fixture prompt cut")
        collector.publish(collector.PromptNotice(ENROLLED, True), prompt, completion)
        require(os.read(read_fd, 1) == b"c", "missing fixture receipt cut")
        collector.publish(collector.LocalCompletion(ENROLLED), prompt, completion)
        require(linux.exit_status(linux.wait(child)) == 0, "fixture client failed")
    finally:
        linux.terminate(child, descriptor)
        os.close(descriptor)
        os.close(read_fd)
        os.close(executable)


def relay(listener, errors):
    try:
        listener.settimeout(10)
        peer, _ = listener.accept()
        with peer:
            peer.settimeout(10)
            for index, frame in enumerate(frames()):
                if index % 2:
                    peer.sendall(frame)
                else:
                    consume(peer, frame)
    except BaseException as error:
        errors.put(error)


def listener():
    stream = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    stream.bind(("127.0.0.1", 0))
    stream.listen(1)
    return stream


def capture_fixture(work):
    binary = Path(sys.executable).read_bytes()
    protected = work / "trusted.json"
    session = work / "session"
    session.mkdir()
    policy = (ARCHIVE / "policy.json").read_bytes()
    (session / "policy.json").write_bytes(policy)
    errors = queue.Queue()
    crossed = []

    class CheckedClient(capture.BoundClient):
        def __init__(self, supervisor, peer, expected_hash, expected_bytes):
            super().__init__(supervisor, peer, expected_hash, expected_bytes)
            try:
                with listener() as wrong, socket.create_connection(wrong.getsockname(), timeout=10):
                    other, _ = wrong.accept()
                    with other:
                        try:
                            self.check(other)
                        except ValueError as error:
                            require(str(error) == "original socket is outside the traced client", str(error))
                            crossed.append(True)
                        else:
                            raise ValueError("accepted the other loopback socket")
            except BaseException:
                self.close()
                raise

    with listener() as local, listener() as remote:
        server = threading.Thread(target=relay, args=(remote, errors))
        server.start()
        pipes = capture.open_session(ENROLLED)
        _, p, c = pipes
        command = [sys.executable, "-B", __file__, "supervise", str(local.getsockname()[1]), str(p), str(c)]
        try:
            with patch.object(capture, "BoundClient", CheckedClient):
                capture.run_capture(command, pipes, ENROLLED, local, remote.getsockname()[1],
                                    capture.sha(binary), len(binary), policy, session, protected,
                                    LAUNCH, time.monotonic() + 10)
        finally:
            server.join(timeout=11)
        require(not server.is_alive(), "fixture relay did not stop")
        if not errors.empty():
            raise errors.get()
    require(crossed == [True], "did not reject the crossed socket at enrollment")

    raw = (session / "socket-returns.json").read_bytes()
    transcript = json.loads(raw)
    run = {
        "launch_id": LAUNCH, "archive_sha256": {path.name: capture.sha(path.read_bytes())
                                                for path in session.iterdir()},
        "approval": {"offer_receipt": {"challenge": frames()[0][4:].hex()}},
        "tcp_returns": len(transcript["calls"]),
    }
    qualifier = runpy.run_path(str(PROOF / "padded-native-v2-live-qualification/check.py"))
    window = qualifier["socket_windows"](session, run)
    journal = json.loads(protected.read_bytes())
    bounds = qualifier["check_observations"](journal, run, window, ENROLLED)
    require(bounds["prompt_ns"][0] <= bounds["prompt_ns"][1]
            and bounds["local_completion_ns"][0] <= bounds["local_completion_ns"][1],
            "journal and socket trace differ on their monotonic origin")
    require(stat.S_IMODE(protected.stat().st_mode) == 0o600, "journal lacks owner-only permissions")
    require("trusted.json" not in run["archive_sha256"], "archival output includes the trusted journal")
    expected = {"policy.json", "public-frames.bin", "socket-returns.json", "summary.json", "native-process.json"}
    require(set(run["archive_sha256"]) == expected, "capture files changed the native archive interface")
    require((session / "public-frames.bin").read_bytes() == (ARCHIVE / "public-frames.bin").read_bytes(),
            "archived public frames changed")
    summary = json.loads((session / "summary.json").read_bytes())
    require(summary["ownership_checks"] == list(capture.INBOUND), "missing an inbound attribution check")
    return len(transcript["calls"])


def reject_unowned():
    with listener() as local:
        with socket.create_connection(local.getsockname(), timeout=10):
            peer, _ = local.accept()
            with peer:
                class Parent:
                    pid = os.getpid()
                    def poll(self):
                        return None
                try:
                    capture.BoundClient(Parent(), peer, "0" * 64, 0)
                except ValueError:
                    pass
                else:
                    raise ValueError("accepted a socket without an owned tracee")


def main():
    with tempfile.TemporaryDirectory(prefix="protected-capture-test-") as directory:
        count = capture_fixture(Path(directory))
    reject_unowned()
    paths = [HERE / "capture.py", HERE / "check.py", Path(collector.__file__),
             PROOF / "padded-native-v2-live-qualification/record.py",
             PROOF / "padded-native-v2-live-qualification/check.py",
             PROOF / "padded-native-v2-event-ingress/ingress.py",
             ROOT / "tee/release/observer_tcp_returns.py",
             PROOF / "padded-client-successor/dev_session.py",
             ARCHIVE / "public-frames.bin", ARCHIVE / "policy.json"]
    return {"fixture_socket_returns_positive": count > 0, "live_x86_witness": False,
            "checked": ["actual sealed ptraced child", "original loopback socket",
                        "actual collector writer and ingress", "shared monotonic journal",
                        "protected qualification handoff", "crossed and unowned sockets rejected"],
            "inputs_sha256": {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
                              for path in paths}}


if __name__ == "__main__":
    if len(sys.argv) > 1:
        {"program": program, "supervise": supervise}[sys.argv[1]](*map(int, sys.argv[2:]))
    else:
        print(json.dumps(main(), indent=2, sort_keys=True))
