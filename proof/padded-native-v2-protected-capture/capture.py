"""Run the trusted observer against an already authorized local native relay."""
import argparse
import fcntl
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import select
import socket
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
RUNNER = PROOF / "padded-native-v2-live-events/collector.py"
sys.path[:0] = [str(PROOF / name) for name in
                ("padded-native-v2-live-qualification", "padded-native-v2-event-ingress",
                 "padded-client-successor")] + [str(ROOT / "tee/release")]
from record import Journal
import dev_session as dev
from ingress import open_session
from observer_tcp_returns import CLIENT as LOCAL, RELAY, Log, ObservedSocket
from run_padded_v2 import CLIENT, CLIENT_BYTES, POLICY, verify_signature

INBOUND = ("offer", "second", "response")
SEALS = fcntl.F_SEAL_WRITE | fcntl.F_SEAL_SHRINK | fcntl.F_SEAL_GROW | fcntl.F_SEAL_SEAL


def sha(data):
    return hashlib.sha256(data).hexdigest()


def process_status(proc):
    return dict(line.split(":", 1) for line in (proc / "status").read_text().splitlines())


def require_traced(proc, supervisor):
    fields = process_status(proc)
    if any(int(fields[key]) != supervisor.pid for key in ("PPid", "TracerPid")) or supervisor.poll() is not None:
        raise ValueError("socket peer is outside the trusted collector")


def socket_binding(proc, connection):
    local = dev.observer._tcp_address(connection.getpeername())
    remote = dev.observer._tcp_address(connection.getsockname())
    with (proc / "net/tcp").open() as table:
        inodes = {row[9] for line in table if (row := line.split())[1:4] == [local, remote, "01"]}
    if len(inodes) != 1 or "0" in inodes:
        raise ValueError("cannot identify the original established client socket")
    inode, = inodes
    owners = [int(fd.name) for fd in (proc / "fd").iterdir()
              if os.readlink(fd) == f"socket:[{inode}]"]
    if len(owners) != 1:
        raise ValueError("original socket is outside the traced client")
    return owners[0], int(inode)


def file_identity(info):
    return info.st_dev, info.st_ino


class BoundClient:
    def __init__(self, supervisor, peer, expected_hash, expected_bytes):
        main = Path("/proc") / str(supervisor.pid)
        children = (main / "task" / str(supervisor.pid) / "children").read_text().split()
        if len(children) != 1:
            raise ValueError("expected one client owned by the collector")
        pid = int(children[0])
        proc = Path("/proc") / str(pid)
        self._pidfd = os.pidfd_open(pid)
        self._exe = None
        try:
            self._supervisor = supervisor
            self._proc = proc
            self._require_live()
            self._exe = os.open(proc / "exe", os.O_RDONLY | os.O_CLOEXEC)
            self._image = file_identity(os.fstat(self._exe))
            if fcntl.fcntl(self._exe, fcntl.F_GET_SEALS) & SEALS != SEALS:
                raise ValueError("traced client image is not sealed")
            with os.fdopen(os.dup(self._exe), "rb") as image:
                data = image.read(expected_bytes + 1)
            if len(data) != expected_bytes or sha(data) != expected_hash:
                raise ValueError("different traced client executable")
            self._stream = socket_binding(proc, peer)
            self.check(peer)
        except BaseException:
            self.close()
            raise

    def _require_live(self):
        wait = select.poll()
        wait.register(self._pidfd, select.POLLIN)
        if wait.poll(0):
            raise ValueError("the original traced client exited")
        require_traced(self._proc, self._supervisor)

    def check(self, peer):
        self._require_live()
        if (file_identity((self._proc / "exe").stat()) != self._image
                or socket_binding(self._proc, peer) != self._stream):
            raise ValueError("traced executable or socket identity changed")
        self._require_live()

    def close(self):
        if self._exe is not None:
            os.close(self._exe)
            self._exe = None
        if self._pidfd is not None:
            os.close(self._pidfd)
            self._pidfd = None


def accept(listener, child, deadline):
    while child.poll() is None:
        listener.settimeout(min(dev.observer._remaining(deadline), 0.1))
        try:
            peer, _ = listener.accept()
            return peer
        except TimeoutError:
            continue
    raise ValueError("collector exited before the selected client connected")


def wait_notice(poll, deadline):
    while True:
        observed = poll()
        if observed is not None:
            return observed
        time.sleep(min(0.001, dev.observer._remaining(deadline)))


class LocalPeer(ObservedSocket):
    def __init__(self, stream, owner, trace, deadline, journal):
        super().__init__(stream, LOCAL, trace, deadline)
        self._owner = owner
        self._journal = journal
        self.checked = []

    def sendall(self, data):
        phase = INBOUND[len(self.checked)]
        self._owner.check(self.stream)
        self.checked.append(phase)
        super().sendall(data)
        if phase == "second":
            prompt = wait_notice(self._journal.poll_prompt, self.deadline)
            if prompt.accepted is not True:
                raise ValueError("the successful fixture requires prompt acceptance")


def protect(destination, record):
    fd = os.open(destination, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    with os.fdopen(fd, "w") as stream:
        json.dump(record, stream, indent=2, sort_keys=True)
        stream.write("\n")


def run_capture(command, pipes, address, peer_listener, upstream_port, binary_pin, binary_size,
                approved, output, protected, launch_id, deadline):
    trace = Log()
    ingress, prompt_writer, completion_writer = pipes
    journal = Journal(ingress, trace, address)
    report = {"client_sha256": binary_pin, "policy_sha256": sha(approved),
              "observed_payload_bytes": {}, "prompt": "hello", "token_limit": 2}
    try:
        try:
            child = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                     stderr=subprocess.DEVNULL, pass_fds=(prompt_writer, completion_writer))
        finally:
            os.close(prompt_writer)
            os.close(completion_writer)
        with child:
            try:
                child.stdin.write(b"hello")
                child.stdin.close()
                child.stdin = None
                with accept(peer_listener, child, deadline) as peer:
                    peer_listener.close()
                    owner = BoundClient(child, peer, binary_pin, binary_size)
                    try:
                        with socket.create_connection(("127.0.0.1", upstream_port),
                                                      dev.observer._remaining(deadline)) as socket_upstream:
                            local = LocalPeer(peer, owner, trace, deadline, journal)
                            upstream = ObservedSocket(socket_upstream, RELAY, trace, deadline)
                            with (output / "public-frames.bin").open("x+b") as stream:
                                dev.forward(local, upstream, deadline, approved, stream, report)
                            stdout, _ = child.communicate(timeout=dev.observer._remaining(deadline))
                            if child.returncode or stdout != b"Hello!":
                                raise ValueError("unexpected public fixture result")
                            wait_notice(journal.poll_completion, deadline)
                            dev.observer._expect_eof(local, deadline)
                            report.update(answer="Hello!", client_exit=0, ownership_checks=local.checked)
                    finally:
                        owner.close()
            finally:
                if child.poll() is None:
                    child.kill()
    finally:
        ingress.stop()
    sockets = (json.dumps(trace.archive(), indent=2) + "\n").encode()
    (output / "socket-returns.json").write_bytes(sockets)
    (output / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    (output / "native-process.json").write_text(json.dumps({
        "machine": platform.machine(), "checks": [[stage, binary_pin] for stage in report["ownership_checks"]],
    }, indent=2) + "\n")
    frames = (output / "public-frames.bin").read_bytes()
    if len(frames) < 36 or frames[:4] != b"\0\0\0\x20":
        raise ValueError("missing the original challenge frame")
    run = {"launch_id": launch_id, "archive_sha256": {"socket-returns.json": sha(sockets)},
           "approval": {"offer_receipt": {"challenge": frames[4:36].hex()}}}
    protect(protected, journal.completed_fixture(run))


def collect(client, policy, operator_key, port, address, launch, output, journal, timeout=240):
    if sys.platform != "linux" or platform.machine() != "x86_64":
        raise ValueError("protected collection requires native Linux x86_64")
    if not math.isfinite(timeout) or timeout <= 0 or not 0 < port < 65536:
        raise ValueError("invalid authorized relay or deadline")
    if output.resolve() == journal.resolve() or output.resolve() in journal.resolve().parents:
        raise ValueError("keep the protected journal outside the archival session")
    if journal.exists():
        raise ValueError("protected journal already exists")
    approved = verify_signature(policy, operator_key)
    if sha(approved) != POLICY:
        raise ValueError("different operator-approved policy")
    with client.open("rb") as image:
        binary = image.read(CLIENT_BYTES + 1)
    if len(binary) != CLIENT_BYTES or sha(binary) != CLIENT:
        raise ValueError("different selected client")
    launch_id = json.loads(launch.read_bytes())["EnclaveID"]
    if not isinstance(launch_id, str) or not launch_id:
        raise ValueError("missing authorized launch identity")
    output.mkdir(mode=0o700)
    (output / "policy.json").write_bytes(approved)
    deadline = time.monotonic() + timeout
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen(1)
        pipes = open_session(address)
        _, prompt_writer, completion_writer = pipes
        command = (sys.executable, "-B", RUNNER, client, policy, operator_key,
                   f"127.0.0.1:{listener.getsockname()[1]}", "2", str(address),
                   "--prompt-fd", str(prompt_writer), "--completion-fd", str(completion_writer))
        run_capture(command, pipes, address, listener, port, CLIENT, CLIENT_BYTES,
                    approved, output, journal, launch_id, deadline)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("client", "policy", "operator-key", "launch", "output", "journal"):
        parser.add_argument("--" + field, required=True, type=Path)
    for field in ("port", "address"):
        parser.add_argument("--" + field, required=True, type=int)
    parser.add_argument("--timeout", type=float, default=240)
    try:
        collect(**vars(parser.parse_args()))
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        parser.exit(1, str(error) + "\n")
