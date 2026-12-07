"""Exercise stopped challenge writes of a pinned V3 client on a local socket."""
import argparse
import os
from pathlib import Path
import re
import socket
import subprocess
import tempfile

from addressed_reference import digest
from trusted_mailbox_epoch import EARLY_CUTOFF_CLIENT, PRELOADED_CLIENT


def capture(client, policy, role, fault):
    with tempfile.TemporaryDirectory() as temp, socket.socket() as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen()
        listener.settimeout(5)
        trace = Path(temp) / "writes"
        command = ["strace", "-xx", "-s", "64", "-o", str(trace), "-e", "trace=sendto"]
        if fault:
            command.extend(["-e", "inject=sendto:" + fault])
        command.extend([client, policy, f"127.0.0.1:{listener.getsockname()[1]}", "2"])
        child = subprocess.Popen(command, env=dict(os.environ, V3_TRUSTED_CLIENT_ROLE=role),
                                 stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        try:
            with listener.accept()[0] as peer:
                peer.settimeout(5)
                # The peer supplies no offer. Its read side stays open until EOF.
                peer.shutdown(socket.SHUT_WR)
                wire = bytearray()
                while part := peer.recv(64):
                    wire.extend(part)
            stdout, stderr = child.communicate(timeout=5)
            assert child.returncode == 1 and not stdout and b"request failed" in stderr
        finally:
            child.kill()
            child.wait()

        calls = []
        for line in trace.read_text().splitlines():
            if line.startswith("sendto("):
                match = re.fullmatch(r'sendto\(\d+, "((?:\\x[0-9a-f]{2})+)", (\d+), MSG_NOSIGNAL, NULL, 0\)\s+= (.*)',line)
                assert match, line
                data = bytes.fromhex(match[1].replace("\\x",""))
                assert len(data) == int(match[2])
                calls.append((data, match[3]))
        return calls, bytes(wire)


def check(client, policy):
    if digest(client) not in (PRELOADED_CLIENT, EARLY_CUTOFF_CLIENT):
        raise ValueError("expected a pinned fixed-input or early-cutoff client")
    header = bytes([0,0,0,32])
    cases = [None, "error=EINTR:when=1", "error=EINTR:when=2", "retval=7:when=2",
             "retval=0:when=2", "error=EPIPE:when=2", "error=EPIPE:when=1"]
    for role in ("genuine","cover"):
        for fault in cases:
            calls, wire = capture(client, policy, role, fault)
            assert calls[0][0] == header
            index = 0 if fault and fault.endswith("=1") else 1
            if fault:
                assert "(INJECTED)" in calls[index][1]
                result = fault.split(":")[0].split("=")[1]
                assert result in calls[index][1].split()
            if fault == "error=EPIPE:when=1":
                assert len(calls)==1 and wire==b""
                continue
            first_body = 2 if fault=="error=EINTR:when=1" else 1
            assert calls[first_body-1] == (header,"4")
            draw = calls[first_body][0]
            assert len(draw)==32
            if fault in ("retval=0:when=2","error=EPIPE:when=2"):
                assert len(calls)==2 and wire==header
            elif fault=="retval=7:when=2":
                # strace supplies a count without transmitting the first seven bytes.
                assert len(calls)==3 and calls[-1]==(draw[7:],"25") and wire==header+draw[7:]
            else:
                extra = int(fault=="error=EINTR:when=2")
                assert len(calls)==first_body+1+extra and calls[-1]==(draw,"32") and wire==header+draw
    print("Verified seven challenge write outcomes for each role.")


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("policy",type=Path)
    args = cli.parse_args()
    check(args.client, args.policy)
