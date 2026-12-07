"""Run one selected client across the two framed handshakes and original connect return."""

import json
import random
import re
import socket
import struct
import subprocess
import tempfile

from check_decoder import HERE, integration
from embedding_vectors import build_linked_runner
from kv_lifetime_machine import require
from responder_owner_vectors import (
    BASE,
    NAME,
    STATIC,
    client,
    digest,
    exchange,
    flight,
    hkdf,
    invoke,
)


def receive(sock, n):
    data = bytearray()
    while len(data) < n:
        part = sock.recv(n - len(data))
        require(part, "early client EOF")
        data.extend(part)
    return bytes(data)


def run(service, selected, root, clang, lld, qemu):
    def row(p, k):
        return json.loads(p.read_bytes())[k]

    original = (STATIC / "client_initiate_record_vectors.S").read_text()
    prefix = original[: original.index("    add x0, x26, #1280")]
    prefix = (
        prefix.replace("sub sp, sp, #2, lsl #12", "sub sp, sp, #5, lsl #12")
        .replace("mov x26, sp", "add x26, sp, #3, lsl #12")
        .replace("#96", "#104")
        .replace("add x19, x26, #512", "add x19, sp, #0xb80")
    )

    def build(n, elf, layout, source, h):
        w = root / n
        w.mkdir()
        return build_linked_runner(elf, w, clang, lld, layout, source, h)

    layout = {
        "client_connect": row(
            HERE / "responder-owner-client-layout.json", "client_connect"
        )
    }
    guest = build(
        "client",
        selected,
        layout,
        prefix
        + ".set client_ready_call,client_connect+0x95c\n"
        + (HERE / "client_second_socket.S").read_text()
        + original[original.index("fill_random:") :],
        client.client.IMAGE,
    )
    se = {
        "finish": row(HERE / "finished-channel-layout.json", "finish"),
        "build_responder": row(
            STATIC / "responder-initial-layout.json", "build_responder"
        ),
    }
    server = build(
        "service",
        service,
        se,
        (HERE / "responder_owner_service.S").read_text(),
        integration.prepare_reset.RECORDED,
    )
    rng = random.Random(20261128223)
    counts = {}
    for cpu in ("max", "cortex-a53"):
        trials = []
        for i in range(4):
            a, s, b, binding = [rng.randbytes(32) for _ in range(4)]
            remote = exchange(s, BASE)
            ck1, h1, first = flight(
                NAME, digest(digest(NAME + binding) + remote), a, remote
            )
            ck2, _, second = flight(ck1, h1, b, exchange(a, BASE))
            t1, t2 = hkdf(ck2, b"")
            external, client_fd = socket.socketpair()
            with external, client_fd, tempfile.TemporaryFile() as inp:
                external.settimeout(10)
                inp.write(a + remote + binding + struct.pack("<Q", client_fd.fileno()))
                inp.seek(0)
                with subprocess.Popen(
                    [qemu, "-strace", "-cpu", cpu, guest],
                    stdin=inp,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    pass_fds=(client_fd.fileno(),),
                ) as proc:
                    try:
                        inherited = client_fd.fileno()
                        client_fd.close()
                        try:
                            header = receive(external, 4)
                            wire = receive(external, 48)
                        except ValueError:
                            out, err = proc.communicate(timeout=10)
                            raise ValueError(
                                f"early exit {proc.returncode}: {err!r} out {out[-33:]!r}"
                            )
                        require(
                            header == struct.pack(">I", 48) and wire == first,
                            "original client emitted wrong framed first flight",
                        )
                        channel = invoke(
                            qemu, cpu, server, s + remote + binding + b + wire
                        )
                        require(
                            channel == b"\1" + second + t2 + t1,
                            "service produced wrong reply/keys",
                        )
                        framed = struct.pack(">I", 48) + channel[1:49]
                        for start in range(0, len(framed), 1 + i):
                            external.sendall(framed[start : start + 1 + i])
                        out, err = proc.communicate(timeout=10)
                        require(
                            proc.returncode == 0 and len(out) == 304,
                            f"actual client RET {proc.returncode}: {err!r}",
                        )
                        for operation in ("sendto", "recvfrom"):
                            pattern = (
                                rf"^\d+ {operation}\({inherited},[^\n]*?\) = (\d+)$"
                            )
                            n = sum(
                                map(
                                    int, re.findall(pattern, err.decode(), re.MULTILINE)
                                )
                            )
                            require(n == 52, f"wrong {operation} total {n}")
                        require(
                            out[:64] == channel[81:113] + channel[49:81]
                            and out[:64] == t1 + t2
                            and out[64:128] == remote + binding
                            and out[192:288] == wire + second
                            and out[288:292] == bytes(4),
                            "client original returned keys, peer, binding, transcripts or flags",
                        )
                    finally:
                        if proc.poll() is None:
                            proc.kill()
                            proc.wait()
            trials.append(
                {
                    "first_wire_sha256": digest(wire).hex(),
                    "second_wire_sha256": digest(second).hex(),
                    "client_key_pair_sha256": digest(out[:64]).hex(),
                }
            )
        counts[cpu] = trials
    return counts
