"""Drive the stock client with one predeclared public workload."""
import argparse
import json
from pathlib import Path
import socket
import subprocess
import sys
import time

ARTICLE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ARTICLE))
from native_client_session import selected_client, sha
from capture import dev, local


def collect(case, client, policy, port, out):
    prompt = b" hello" * 64 if case == "long" else b"hello"
    raw_policy = policy.read_bytes()
    digest = selected_client(client)
    deadline = time.monotonic() + 180
    log = local.tcp.Log()
    report = {"case": case, "prompt": prompt.decode(), "token_limit": 2, "client_sha256": digest,
              "policy_sha256": sha(policy), "observed_payload_bytes": {}, "receipt_forwarded": False}
    out.mkdir()
    (out / "policy.json").write_bytes(raw_policy)
    class Client(local.ClientPeer):
        def sendall(self, data):
            if not (Path("/proc") / str(self.child.pid) / "exe").samefile(client):
                raise ValueError("unexpected client executable")
            super().sendall(data)

    class Relay(local.tcp.ObservedSocket):
        def sendall(self, data):
            super().sendall(data)
            if report["stage"] == "forward_request":
                if case == "cancel":
                    self.stream.shutdown(socket.SHUT_WR)
                if case == "slow-reader":
                    time.sleep(3)
            elif report["stage"] == "forward_receipt":
                report["receipt_forwarded"] = True

    with socket.socket() as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen(1)
        addr = f"127.0.0.1:{listener.getsockname()[1]}"
        with subprocess.Popen([client, policy, addr, "2"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE) as child:
            try:
                child.stdin.write(prompt)
                child.stdin.close()
                child.stdin = None
                with dev.observer._accept_child(listener, child, deadline) as peer:
                    with socket.create_connection(("127.0.0.1", port), 120) as upstream:
                        local_peer = Client(peer, child, log, deadline)
                        relay = Relay(upstream, local.tcp.RELAY, log, deadline)
                        with (out / "public-frames.bin").open("x+b") as frames:
                            try:
                                dev.forward(local_peer, relay, deadline, raw_policy, frames, report)
                            except (ValueError, OSError) as exc:
                                if case != "cancel":
                                    raise
                                report["interruption"] = str(exc)
                        report["ownership_checks"] = local_peer.checked
                stdout, stderr = child.communicate(timeout=15)
                report.update(answer=stdout.decode(), client_exit=child.returncode,
                              client_stderr=stderr.decode(errors="replace"))
            finally:
                if child.poll() is None:
                    child.kill()
                (out / "socket-returns.json").write_text(json.dumps(log.archive()))
                (out / "summary.json").write_text(json.dumps(report, indent=2))


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("case", choices=("short", "long", "cancel", "slow-reader"))
    cli.add_argument("client", type=Path)
    cli.add_argument("policy", type=Path)
    cli.add_argument("port", type=int)
    cli.add_argument("out", type=Path)
    args = cli.parse_args()
    collect(**vars(args))
