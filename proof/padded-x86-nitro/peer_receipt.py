"""Replay an adaptive receipt schedule using only the two peer sockets as inputs."""
import argparse
from contextlib import ExitStack
import hashlib
import json
from pathlib import Path
import platform
import socket
import subprocess
import sys

import paired_receipt as paired
from pending_response import HERE, VSOCK_LOCAL, read_exact, sha


def exchange(peers, mode):
    events = []
    receipts = []
    for address, peer in enumerate(peers):
        header = read_exact(peer, 4)
        size = int.from_bytes(header, "big")
        if size != 61470:
            raise ValueError("unexpected public padded response length")
        body = read_exact(peer, size)
        events.append(["response", address, sha(header + body)])
        digest = hashlib.sha256(body).digest()
        receipt = len(digest).to_bytes(4, "big") + digest
        receipts.append(receipt)
        peer.sendall(receipt[:-1])
        events.append(["sent_prefix", address, receipt[:-1].hex()])

    first = min(range(len(peers)), key=lambda i: receipts[i][-1])
    other = 1 - first
    for address in (first, other):
        if address == other and mode == "shutdown":
            peers[address].shutdown(socket.SHUT_WR)
            events.append(["shutdown_write", address])
        else:
            source = first if mode == "crossed" else address
            last = receipts[source][-1:]
            peers[address].sendall(last)
            events.append(["sent_last", address, last.hex()])
        if peers[address].recv(1) != b"":
            raise ValueError("expected peer EOF")
        events.append(["peer_eof", address])
    return first, events


def run(service, order, mode):
    with ExitStack() as stack:
        peers = []
        children = []
        for index in order:
            with socket.socket(socket.AF_VSOCK, socket.SOCK_STREAM) as listener:
                listener.bind((VSOCK_LOCAL, socket.VMADDR_PORT_ANY))
                listener.listen(1)
                peer = stack.enter_context(socket.socket(socket.AF_VSOCK, socket.SOCK_STREAM))
                peer.settimeout(10)
                peer.connect(listener.getsockname())
                with listener.accept()[0] as endpoint:
                    fd = endpoint.fileno()
                    worker = subprocess.Popen([sys.executable, "-B", paired.__file__, str(service),
                                               "--worker", str(index), str(fd)],
                                              pass_fds=(fd,), stdout=subprocess.PIPE)
                    stack.callback(paired.cleanup, worker)
                peers.append(peer)
                children.append(worker)

        first, events = exchange(peers, mode)
        # The observer has already stopped. Audit worker returns and archive identities.
        statuses = []
        for address, worker in enumerate(children):
            output, _ = worker.communicate(timeout=10)
            lines = output.splitlines()
            if worker.returncode or len(lines) != 2 or lines[1] not in (b"0", b"1"):
                raise ValueError("missing measured worker return")
            statuses.append(int(lines[1]))
            if statuses[-1] != int(address == first or mode == "honest"):
                raise ValueError("unexpected measured worker return")
            frame, _ = paired.archived(order[address])
            if events[2*address] != ["response", address, sha(frame)]:
                raise ValueError("different public response")
        return dict(order=order, mode=mode, first=first, public_events=events, postrun_returns=statuses)


def check(service):
    if platform.machine() != "x86_64":
        raise ValueError("requires native x86_64")
    prior = HERE / "paired-receipt-evidence.json"
    pins = json.loads(prior.read_bytes())
    for name, digest in pins["inputs_sha256"].items():
        if sha((HERE / name).read_bytes()) != digest:
            raise ValueError("different paired-receipt input " + name)
    service_hash = sha(service.read_bytes())
    if service_hash != pins["service_sha256"]:
        raise ValueError("different service")
    runs = [run(service, order, mode) for order in ((0, 1), (1, 0))
            for mode in ("honest", "crossed", "shutdown")]
    if {row["first"] for row in runs} != {0, 1}:
        raise ValueError("missing address selection")
    return dict(machine=platform.machine(), kernel=platform.release(), transport="Linux AF_VSOCK CID_LOCAL",
                service_sha256=service_hash, inputs_sha256={p.name: sha(p.read_bytes())
                for p in (Path(__file__), prior)}, runs=runs)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service", type=Path)
    print(json.dumps(check(parser.parse_args().service.resolve()), indent=2, sort_keys=True))
