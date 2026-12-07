"""Observe genuine guest accept4/sendto return counts and the corresponding peer bytes."""

import hashlib
import json
import re
import socket
import struct
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from pathlib import Path

from check_decoder import HERE
from embedding_vectors import build_linked_runner
from kv_lifetime_machine import require


def vector(qemu, cpu, guest, root, sequence, chosen, n, short):
    # AF_UNIX exercises Linux stream descriptor and byte semantics without Nitro.
    # Two live listeners with queued clients give the selector a real alternative.
    listeners = [socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) for _ in range(2)]
    peers = [socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) for _ in range(2)]
    try:
        for i, (listener, peer) in enumerate(zip(listeners, peers)):
            address = str(root / f"sock-{sequence}-{i}")
            listener.bind(address)
            listener.listen(1)
            peer.connect(address)
        listener = listeners[chosen].fileno()
        seed = hashlib.sha256(
            struct.pack("<4I", sequence, chosen, n, int(short))
        ).digest()
        request_id = seed[:8]
        request_key = hashlib.sha256(seed + b"request").digest()
        response_key = hashlib.sha256(seed + b"response").digest()
        request = ChaCha20Poly1305(request_key).encrypt(
            bytes(12), b"\x01" + request_id + struct.pack(">II", 1, 2) + b"hi", b""
        )
        plain_body = (seed * ((n + 31) // 32))[: n - 26]
        body = ChaCha20Poly1305(response_key).encrypt(
            bytes(12), b"\x02" + request_id + b"\x00" + plain_body, b""
        )
        require(len(request) == 35 and len(body) == n, "incorrect independent record")
        for i, peer in enumerate(peers):
            peer.settimeout(10)
            peer.sendall(
                struct.pack(">I", len(request))
                + (request if i == chosen else bytes(len(request)))
            )

        def acknowledge():
            result = bytearray()
            while len(result) < 4 + n:
                chunk = peers[chosen].recv(4 + n - len(result))
                if not chunk:
                    raise ValueError("service stopped before its whole success frame")
                result.extend(chunk)
            require(
                result == struct.pack(">I", n) + body,
                "peer received a different ciphertext",
            )
            receipt = hashlib.sha256(result[4:]).digest()
            peers[chosen].sendall(struct.pack(">I", 32) + receipt)
            return bytes(result)

        with ThreadPoolExecutor(max_workers=1) as workers:
            complete = None if short else workers.submit(acknowledge)
            run = subprocess.run(
                [qemu, "-strace", "-cpu", cpu, guest],
                input=struct.pack("<IIQ", listener, short, n) + body,
                capture_output=True,
                pass_fds=tuple(s.fileno() for s in listeners),
                timeout=30,
            )
            require(
                run.returncode == 0 and len(run.stdout) == 43 + (0 if short else 32),
                "linked socket session failed: " + run.stderr.decode()[-1500:],
            )
            observed = bytearray() if short else bytearray(complete.result())
        fd, status = struct.unpack("<ii", run.stdout[:8])
        require(
            run.stdout[8:43] == request
            and (short or run.stdout[43:] == hashlib.sha256(body).digest()),
            "selected request or received receipt differs",
        )
        lines = run.stderr.decode()
        accepts = re.findall(r"^\d+ accept4\((\d+),[^\n]*?\) = (\d+)$", lines, re.M)
        require(
            accepts == [(str(listener), str(fd))]
            and fd not in [x.fileno() for x in listeners],
            "worker did not receive a fresh accepted descriptor",
        )
        sends = re.findall(
            r"^\d+ sendto\((\d+),(.+?),(\d+),(MSG_NOSIGNAL|16384|0x4000),[^\n]*?\) = (-?\d+)(?: errno=(\d+)[^\n]*)?$",
            lines,
            re.M,
        )
        require(
            sends
            and all(
                int(x[0]) == fd and x[3] in ("MSG_NOSIGNAL", "16384", "0x4000")
                for x in sends
            ),
            "incorrect concrete send trace: " + lines[-650:],
        )
        for s in listeners:
            s.close()
        reads = re.findall(
            r"^\d+ recvfrom\((\d+),[^,]+,(\d+),[^\n]*?\) = (\d+)$", lines, re.M
        )
        received = [int(rc) for _, _, rc in reads]
        require(
            received == ([4, 35] if short else [4, 35, 4, 32])
            and all(int(f) == fd for f, _, _ in reads),
            "original frame reads did not share the accepted descriptor: "
            + lines[-1400:],
        )
        events = re.findall(r"^\d+ (accept4|recvfrom|sendto)\(", lines, re.M)
        require(
            events
            == ["accept4", "recvfrom", "recvfrom"]
            + ["sendto"] * len(sends)
            + ([] if short else ["recvfrom", "recvfrom"]),
            "incorrect original socket event ordering",
        )
        peers[chosen].settimeout(5)
        while True:
            r = peers[chosen].recv(65536)
            if not r:
                break
            observed.extend(r)
        # Closing the other listener can reset its still-unaccepted connection.
        peers[1 - chosen].settimeout(5)
        try:
            decoy = peers[1 - chosen].recv(65536)
        except ConnectionResetError:
            decoy = b""
        require(not decoy, "frame appeared on the other connection")
        requested = [int(x[2]) for x in sends]
        returned = [int(x[4]) for x in sends]
        require(requested[:2] == [4, n] and returned[0] == 4, "incorrect frame setup")
        if short:
            require(
                status == 3
                and len(sends) >= 3
                and 0 < returned[1] < n
                and returned[-1] == -1
                and sends[-1][5] == "11",
                f"missing real positive short write followed by EAGAIN: {status}, {sends}",
            )
        else:
            require(
                status == 255 and returned == [4, n], "ordinary frame send incomplete"
            )
        left = n
        for j in range(1, len(sends)):
            require(requested[j] == left, "next syscall requested an incorrect suffix")
            if returned[j] >= 0:
                left -= returned[j]
        total = sum(max(0, rc) for rc in returned)
        require(
            len(observed) == total
            and observed == (struct.pack(">I", n) + body)[:total],
            "peer bytes do not match syscall-accepted prefix",
        )
        return {
            "cpu": cpu,
            "selected_listener": chosen,
            "payload": n,
            "limited_socket": short,
            "send_requests": requested,
            "listener_fd": listener,
            "accepted_fd": fd,
            "send_returns": returned,
            "recv_returns": received,
            "events": events,
            "request_sha256": hashlib.sha256(request).hexdigest(),
            "response_sha256": hashlib.sha256(body).hexdigest(),
            "decoy_bytes": len(decoy),
            "peer_bytes": len(observed),
            "wire_sha256": hashlib.sha256(observed).hexdigest(),
        }
    finally:
        for sock in [*peers, *listeners]:
            sock.close()


def run(elf, digest, layout, clang, lld, qemu):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        guest = build_linked_runner(
            elf,
            root,
            clang,
            lld,
            {k: layout[k] for k in ("listener_accept", "frame", "checked_read")},
            (HERE / "accepted_socket_fixture.S").read_text(),
            digest,
        )
        results = []
        for cpu in ("max", "cortex-a53"):
            for chosen in (0, 1):
                for n, short in (
                    (26, False),
                    (48, False),
                    (61466, False),
                    (61466, True),
                ):
                    results.append(
                        vector(qemu, cpu, guest, root, len(results), chosen, n, short)
                    )
        return results
