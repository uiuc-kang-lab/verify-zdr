"""Prepare the pinned public-fixture caller in a detached read-only container."""
from contextlib import contextmanager
from hashlib import sha256
import os
from pathlib import Path
import socket
import subprocess
import sys
from tempfile import TemporaryDirectory
from uuid import uuid4

PROFILE = "prepared-detached-v1"
MAX_EVIDENCE = 96 + 16384


def inside(args):
    with socket.socket(socket.AF_UNIX, socket.SOCK_SEQPACKET) as control:
        control.connect("/caller-control")
        control.sendall(b"R")
        # Preparation can wait for both guests to boot. The caller is started
        # only after the host activates this session.
        if control.recv(1) != b"S":
            return 1
        run = subprocess.run(args, stdin=control, stdout=subprocess.PIPE,
                             stderr=subprocess.DEVNULL, timeout=660)
        evidence = run.stdout
        ok = run.returncode == 0 and len(evidence) <= MAX_EVIDENCE
        if not ok:
            evidence = b""
        control.sendall(bytes([int(ok)]) + len(evidence).to_bytes(2, "big")
                        + evidence.ljust(MAX_EVIDENCE, b"\0"))
        return 0 if ok else 1


class PreparedCaller:
    def __init__(self, control):
        self.control = control

    def submit(self, record):
        if len(record) != 65:
            raise ValueError("expected a fixed public fixture")
        self.control.sendall(b"S")
        self.control.sendall(record)
        self.control.shutdown(socket.SHUT_WR)

    def finish(self, evidence_file):
        self.control.settimeout(30)
        data, _, flags, _ = self.control.recvmsg(MAX_EVIDENCE + 3)
        if len(data) != MAX_EVIDENCE + 3 or flags & socket.MSG_TRUNC:
            raise ValueError("truncated prepared caller result")
        size = int.from_bytes(data[1:3], "big")
        if (data[0] != 1 or not 96 < size <= MAX_EVIDENCE or any(data[3+size:])
                or self.control.recv(1)):
            raise ValueError("invalid prepared caller result")
        with evidence_file.open("xb") as output:
            output.write(data[3:3+size])


@contextmanager
def prepared(image, client, args, report):
    name = "v3-prepared-caller-" + uuid4().hex
    with TemporaryDirectory() as directory, socket.socket(socket.AF_UNIX, socket.SOCK_SEQPACKET) as listener:
        path = Path(directory) / "control"
        listener.bind(str(path))
        uid, gid = (65534, 65534) if os.geteuid() == 0 else (os.geteuid(), os.getegid())
        if os.geteuid() == 0:
            os.chown(path, uid, gid)
        path.chmod(0o600)
        listener.listen(1)
        listener.settimeout(30)
        cmd = ["docker", "run", "--detach", "--name", name, "--network", "host", "--read-only",
               "--cap-drop", "ALL", "--security-opt", "no-new-privileges", "--user", f"{uid}:{gid}",
               "--log-driver", "none", "-v", f"{client.resolve()}:/caller:ro",
               "-v", f"{Path(__file__).resolve()}:/prepare.py:ro", "-v", f"{path}:/caller-control:ro",
               image, "python3", "-I", "-B", "/prepare.py", "/caller", *args]
        try:
            with subprocess.Popen(cmd, stdout=subprocess.DEVNULL) as cli:
                try:
                    if cli.wait(timeout=90) != 0:
                        raise ValueError("prepared caller startup failed")
                finally:
                    if cli.poll() is None:
                        cli.kill()
            report.update(caller_launch_profile=PROFILE, caller_prepare_cli_pid=cli.pid,
                          caller_prepare_wrapper_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                          caller_prepare_image=image)
            control, _ = listener.accept()
            with control:
                control.settimeout(30)
                if control.recv(1) != b"R":
                    raise ValueError("missing prepared caller readiness")
                yield PreparedCaller(control)
        finally:
            # Cleanup also covers a timed-out docker run that created a container.
            subprocess.run(["docker", "rm", "--force", name], check=True,
                           stdout=subprocess.DEVNULL, timeout=90)


if __name__ == "__main__":
    sys.exit(inside(sys.argv[1:]))
