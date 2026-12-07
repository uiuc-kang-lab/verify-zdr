"""Observe the original worker, Snow, and inference-input calls on one live accepted stream."""

import hashlib
import json
import re
import socket
import struct
import subprocess
import tempfile
import time
from pathlib import Path

from check_decoder import HERE
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from embedding_breakpoint import command
from embedding_vectors import build_linked_runner
from kv_lifetime_machine import require
from norm_call_vectors import memory

FRAME, SERVE, DECRYPT, DETACHED = 0xB06440, 0xB0E054, 0xB41EAC, 0xB446C0
UTF, CHAT = 0xB3C408, 0xB0B57C
CASES = (
    "empty_user",
    "user",
    "blocks",
    "maximum",
    "invalid_utf8",
    "wrong_magic",
    "wrong_budget",
    "wrong_type",
    "bad_tag",
    "wrong_key",
    "frame_eof",
    "worker_length",
)


def digest(b):
    return hashlib.sha256(b).hexdigest()


def record(case):
    key = hashlib.sha256(("public fixture key " + case).encode()).digest()
    text = {
        "empty_user": b"",
        "blocks": b"B" * 219,
        "maximum": b"A" * 16384,
        "invalid_utf8": b"\xf0\x80\x80\xaf",
    }.get(case, "h\u00e9\x00llo".encode())
    magic = b"ZNR2" if case == "wrong_magic" else b"ZNR1"
    budget = 257 if case == "wrong_budget" else 7
    plain = (
        bytes([2 if case == "wrong_type" else 1])
        + hashlib.sha256(case.encode()).digest()[:8]
        + magic
        + struct.pack(">I", budget)
        + text
    )
    enc_key = bytes(reversed(key)) if case == "wrong_key" else key
    wire = ChaCha20Poly1305(enc_key).encrypt(bytes(12), plain, b"")
    if case == "bad_tag":
        wire = wire[:-1] + bytes([wire[-1] ^ 1])
    if case == "worker_length":
        wire = wire[:24]
    return key, plain, wire


def advance(conn, pc, forbidden=()):
    pcs = {pc, *forbidden}
    for p in pcs:
        require(command(conn, f"Z0,{p:x},4") == "OK", "failed to install observation")
    require(command(conn, "c").startswith("T05"), f"execution ended before {pc:#x}")
    regs = struct.unpack_from("<33Q", bytes.fromhex(command(conn, "g")))
    require(regs[32] == pc, f"expected {pc:#x}, reached {regs[32]:#x}")
    for p in pcs:
        require(command(conn, f"z0,{p:x},4") == "OK", "failed to remove observation")
    return regs


def exchange(conn, peer, case):
    key, plain, wire = record(case)
    frame = advance(conn, FRAME)
    stream, incoming = frame[1:3]
    fd = int.from_bytes(memory(conn, stream, 4), "little")
    private = frame[21]
    require(
        frame[3:5] == (61466, 61466) and frame[30] == 0xB05C90 and incoming != private,
        "wrong worker frame or owner",
    )
    header = struct.pack(">I", len(wire))
    peer.sendall(header[:1])
    r = advance(conn, 0xB064B0)
    require(
        r[1] == 1 and r[24] == 0, "header did not start with the intended short read"
    )
    peer.sendall(header[1:] + wire[:7])
    r = advance(conn, 0xB06510)
    require(
        r[1] == 7 and r[22] == 0 and r[20] == incoming,
        "body did not start in the wire owner",
    )
    if case == "frame_eof":
        peer.shutdown(socket.SHUT_WR)
        advance(conn, 0xB05D3C, (SERVE, DECRYPT, UTF, CHAT))
        return fd, "frame_error"
    peer.sendall(wire[7:])
    r = advance(conn, 0xB05C90)
    require(
        memory(conn, frame[0], 1) == bytes(1)
        and int.from_bytes(memory(conn, frame[0] + 8, 8), "little") == len(wire)
        and memory(conn, incoming, len(wire)) == wire,
        "frame result differs from accepted stream",
    )
    if case == "worker_length":
        advance(conn, 0xB05D3C, (SERVE, DECRYPT, UTF, CHAT))
        return fd, "worker_length"
    r = advance(conn, SERVE)
    require(
        r[3:7] == (incoming, len(wire), private, len(wire) - 16),
        "worker substituted service slices",
    )
    r = advance(conn, DECRYPT)
    require(
        r[1] == r[3] == 0
        and r[4:8] == (incoming, len(wire), private, len(plain))
        and r[30] == 0xB08048
        and memory(conn, r[0], 32) == key,
        "wrong native receiver inputs",
    )
    r = advance(conn, DETACHED)
    require(
        r[2] == 0
        and r[3:6] == (private, len(plain), incoming + len(plain))
        and memory(conn, private, len(plain)) == wire[:-16]
        and memory(conn, r[5], 16) == wire[-16:],
        "wrong detached ciphertext, destination or tag",
    )
    r = advance(conn, 0xB0E114)
    auth = memory(conn, r[20], 1)[0]
    if case in ("bad_tag", "wrong_key"):
        require(
            auth == 1
            and memory(conn, private, len(plain)) == bytes(len(plain))
            and memory(conn, private + len(plain), 1) == b"\xa7",
            "auth failure or wipe mismatch",
        )
        advance(conn, 0xB05CF8, (UTF, CHAT, 0xB0E204))
        return fd, "auth_error"
    require(
        auth == 0
        and int.from_bytes(memory(conn, r[20] + 8, 8), "little") == len(plain)
        and (r[26], r[27]) == (private, len(plain))
        and memory(conn, private, len(plain)) == plain
        and memory(conn, private + len(plain), 1) == b"\xa7"
        and memory(conn, incoming, len(wire)) == wire,
        "authenticated private slice mismatch",
    )
    if case == "wrong_type":
        advance(conn, 0xB05CF8, (UTF, CHAT, 0xB0E204))
        return fd, "outer_type"
    if case in ("wrong_magic", "wrong_budget"):
        advance(conn, 0xB0E2E0, (UTF, CHAT))
        return fd, "producer_header"
    u = advance(conn, UTF)
    require(
        u[:2] == (private + 17, len(plain) - 17)
        and memory(conn, u[0], u[1]) == plain[17:],
        "UTF-8 did not receive the authenticated user bytes",
    )
    if case == "invalid_utf8":
        advance(conn, 0xB0E3A8, (CHAT,))
        return fd, "utf8_error"
    chat = advance(conn, CHAT)
    require(
        chat[1] == 0
        and chat[3:5] == u[:2]
        and chat[30] == 0xB0E2BC
        and memory(conn, chat[3], chat[4]) == plain[17:],
        "chat did not receive the successful UTF-8 borrow",
    )
    return fd, "chat"


def run_one(root, guest, qemu, cpu, case):
    listen_addr, dbg_addr = (root / part for part in ("peer.sock", "dbg.sock"))
    for p in (listen_addr, dbg_addr):
        p.unlink(missing_ok=True)
    key, plain, wire = record(case)
    with (
        socket.socket(socket.AF_UNIX) as listener,
        socket.socket(socket.AF_UNIX) as peer,
        socket.socket(socket.AF_UNIX) as decoy,
    ):
        listener.bind(str(listen_addr))
        listener.listen(2)
        peer.connect(str(listen_addr))
        decoy.connect(str(listen_addr))
        decoy.sendall(b"\x00\x00\x00\x04junk")
        with tempfile.TemporaryFile() as inp, tempfile.TemporaryFile() as errors:
            inp.write(struct.pack("<Q", listener.fileno()) + key)
            inp.seek(0)
            with subprocess.Popen(
                [qemu, "-strace", "-cpu", cpu, "-g", str(dbg_addr), guest],
                stdin=inp,
                stderr=errors,
                stdout=subprocess.DEVNULL,
                pass_fds=(listener.fileno(),),
            ) as proc:
                try:
                    with socket.socket(socket.AF_UNIX) as conn:
                        conn.settimeout(12)
                        for _ in range(300):
                            try:
                                conn.connect(str(dbg_addr))
                                break
                            except (FileNotFoundError, ConnectionRefusedError):
                                time.sleep(0.01)
                        else:
                            raise TimeoutError("QEMU observer connection")
                        fd, endpoint = exchange(conn, peer, case)
                finally:
                    proc.kill()
                    proc.wait()
            errors.seek(0)
            trace = errors.read().decode()
        accepted = re.findall(
            r"^\d+ accept4\((\d+),[^\n]*\) = (\d+)$", trace, re.MULTILINE
        )
        counts = [
            tuple(map(int, row))
            for row in re.findall(
                r"^\d+ recvfrom\((\d+),[^,]+,(\d+),[^\n]*\) = (\d+)$",
                trace,
                re.MULTILINE,
            )
        ]
        remaining = len(wire) - 7
        require(
            accepted == [(str(listener.fileno()), str(fd))]
            and counts
            == [
                (fd, 4, 1),
                (fd, 3, 3),
                (fd, len(wire), 7),
                (fd, remaining, 0 if case == "frame_eof" else remaining),
            ],
            f"actual accept/recvfrom sequence differs: {trace[-1200:]}",
        )
    return {
        "cpu": cpu,
        "case": case,
        "endpoint": endpoint,
        "wire_sha256": digest(wire),
        "fixture_plaintext_sha256": digest(plain),
        "wire_bytes": len(wire),
        "syscall_requested": [n for _, n, _ in counts],
        "syscall_returned": [n for _, _, n in counts],
        "accepted_fd": fd,
    }


def run(elf, image_hash, clang, lld, qemu):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        symbols = json.loads((HERE / "accepted-socket-layout.json").read_bytes())
        guest = build_linked_runner(
            elf,
            root,
            clang,
            lld,
            {k: symbols[k] for k in ("worker", "listener_accept")},
            (HERE / "accepted_request_fixture.S").read_text(),
            image_hash,
        )
        return [
            run_one(root, guest, qemu, cpu, case)
            for cpu in ("max", "cortex-a53")
            for case in CASES
        ]
