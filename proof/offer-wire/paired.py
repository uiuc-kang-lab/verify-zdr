"""Observe both native processes and forward the bytes from a real service socket."""

from contextlib import contextmanager
import hashlib
import json
from pathlib import Path
import socket
import struct
import subprocess
import tempfile
import time

from machine import HERE
from vectors import ASSET, DEPLOYMENT, FIELDS, KEY, LIMITS, PCRS, observe, receive
from response_vectors import read_memory, write_memory
from wire_vectors import Guest, build_linked_runner

NSM = HERE.parent / "nsm-issuer"


@contextmanager
def guest(qemu, exe, folder, *args, stdout=subprocess.DEVNULL):
    endpoint = folder / "observer.sock"
    endpoint.unlink(missing_ok=True)
    with subprocess.Popen(
        [qemu, "-g", str(endpoint), str(exe), *args],
        stdin=subprocess.DEVNULL,
        stdout=stdout,
        stderr=subprocess.PIPE,
    ) as child:
        try:
            until = time.monotonic() + 20
            with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as c:
                c.settimeout(35)
                while True:
                    if child.poll() is not None:
                        raise ValueError(
                            "debugger exited: " + child.stderr.read().decode()
                        )
                    try:
                        c.connect(str(endpoint))
                        break
                    except (FileNotFoundError, ConnectionRefusedError):
                        if time.monotonic() >= until:
                            raise TimeoutError("QEMU debugger did not listen")
                        time.sleep(0.02)
                with c.makefile("rwb") as ch:
                    yield Guest(ch), child
        finally:
            if child.poll() is None:
                child.kill()


def stop(g, pc):
    g.breakpoint(pc, True)
    g.stopped("c")
    regs = g.registers()
    if regs[32] != pc:
        raise ValueError(f"wrong cutpoint {regs[32]:#x} instead of {pc:#x}")
    g.breakpoint(pc, False)
    return regs


def registers(g, changes):
    raw = bytearray.fromhex(g.command("g"))
    for index, val in changes.items():
        struct.pack_into("<Q", raw, index * 8, val)
    if g.command("G" + raw.hex()) != "OK":
        raise ValueError("cannot set fixture registers")


def emitted(elf, digest, folder, tools, doc):
    layout = {
        "libc_start": json.loads((NSM / "wire-layout.json").read_bytes())[
            "nsm_libc_start"
        ]
    }
    startup = (
        (NSM / "response_fixture.S").read_text().split("// The debugger supplies")[0]
    )
    runner = build_linked_runner(
        elf,
        folder,
        *tools[:2],
        layout,
        startup + (HERE / "service_fixture.S").read_text(),
        digest,
    )
    expected = b"ZTO1" + KEY + DEPLOYMENT + LIMITS + struct.pack(">I", len(doc)) + doc
    complete = struct.pack(">I", len(expected)) + expected
    reader, endpoint = socket.socketpair()
    with (
        reader,
        endpoint,
        guest(tools[2], runner, folder, stdout=endpoint) as (g, child),
    ):
        reader.settimeout(10)
        r = stop(g, 0xB0E484)
        write_memory(g, r[20], DEPLOYMENT)
        write_memory(g, r[29] - 64, KEY)
        write_memory(g, r[31] + 104, bytes(32))
        write_memory(g, r[31] + 0x220, bytes(400) + b"\x01" + bytes(7))
        registers(g, {32: 0xB0E724})
        before = stop(g, 0xB139A4)
        r = stop(g, 0xB891AC)
        _, req, res, cap = struct.unpack("<4Q", g.memory(r[2], 32))
        if (req, cap, r[8], r[1]) != (77, 12288, 29, 0xFFFFFFFFC0200A00):
            raise ValueError("wrong ioctl")
        reply = (
            bytes.fromhex("a16b4174746573746174696f6ea168646f63756d656e74")
            + struct.pack(">BH", 0x59, len(doc))
            + doc
        )
        write_memory(g, res, reply)
        write_memory(g, r[2] + 24, struct.pack("<Q", len(reply)))
        registers(g, {0: 0, 32: 0xB891B0})
        stop(g, 0xB0E780)
        allocation, pointer, extent = struct.unpack("<3Q", g.memory(before[8], 24))
        if (allocation, extent) != (len(doc), len(doc)) or read_memory(
            g, pointer, extent
        ) != doc:
            raise ValueError("wrong native issuer Vec")
        r = stop(g, 0xB4C2DC)
        if struct.unpack("<2Q", g.memory(r[2], 16)) != (pointer, extent):
            raise ValueError("service substituted the returned document")
        pos = 0
        chunks = []
        # Limit the OS request only at SVC to elicit short writes. All pointer,
        # advance and completion logic surrounding it is original machine code.
        for maximum in (1, 3, 17, 257, len(complete)):
            r = stop(g, 0xB8E08C)
            size = min(maximum, r[2])
            part = complete[pos : pos + size]
            remaining = (4 if pos < 4 else len(complete)) - pos
            if (r[0], r[2], r[3], r[8]) != (1, remaining, 0x4000, 206) or read_memory(
                g, r[1], size
            ) != part:
                raise ValueError("wrong native sendto request")
            registers(g, {2: size})
            g.stopped("s")
            captured = receive(reader, size)
            if g.registers()[0] != size or captured != part:
                raise ValueError("wrong socket bytes")
            pos += size
            chunks.append(captured)
        stop(g, 0xB05A6C)
        if pos != len(complete):
            raise ValueError("incomplete physical writes")
    return b"".join(chunks), list(map(len, chunks))


def consumed(client, folder, qemu, wire, doc, alteration=None):
    policy = folder / "policy.json"
    policy.write_text(
        json.dumps(
            dict(
                manifest=dict(
                    version=1,
                    executable_sha256=FIELDS[0].hex(),
                    model_sha256=FIELDS[1].hex(),
                    tokenizer_sha256=FIELDS[2].hex(),
                    model_bytes=1192099840,
                ),
                **{"pcr" + str(i): p.hex() for i, p in enumerate(PCRS)},
            )
        )
    )
    with socket.socket() as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen(1)
        listener.settimeout(15)
        with guest(
            qemu,
            client,
            folder,
            str(policy),
            f"127.0.0.1:{listener.getsockname()[1]}",
            "1",
        ) as (g, child):
            stop(g, 0x382B44)
            r = stop(g, 0x56D9BC)
            with listener.accept()[0] as peer:
                peer.settimeout(15)
                if (
                    receive(peer, 4) != struct.pack(">I", 32)
                    or len(receive(peer, 32)) != 32
                ):
                    raise ValueError("wrong native challenge")
                if alteration == "magic":
                    wire = wire[:4] + bytes([wire[4] ^ 1]) + wire[5:]
                if alteration == "truncated":
                    peer.sendall(wire[:-1])
                    peer.shutdown(socket.SHUT_WR)
                    g.breakpoint(0x524430, True)
                    stop(g, 0x3833F8)
                    if (
                        g.command("c") != "W01"
                        or peer.recv(1)
                        or child.wait(timeout=10) != 1
                    ):
                        raise ValueError(
                            "truncated offer reached the decoder or first flight"
                        )
                    return [], ["0x3833f8"]
                pos = 0
                chunks = []
                for maximum in (2, 2, 5, 128, 186, len(wire)):
                    if pos:
                        r = stop(g, 0x56D9BC)
                    size = min(maximum, r[2])
                    remaining = (4 if pos < 4 else len(wire)) - pos
                    if (r[2], r[3], r[8]) != (remaining, 0, 207):
                        raise ValueError("wrong native recvfrom request")
                    peer.sendall(wire[pos : pos + size])
                    g.stopped("s")
                    if (
                        g.registers()[0] != size
                        or read_memory(g, r[1], size) != wire[pos : pos + size]
                    ):
                        raise ValueError("wrong native receive bytes")
                    chunks.append(size)
                    pos += size
                if pos != len(wire):
                    raise ValueError("incomplete delivery")
                peer.shutdown(socket.SHUT_WR)
                if alteration == "magic":
                    g.breakpoint(0x523EEC, True)
                    r = stop(g, 0x524430)
                    if read_memory(g, r[0], r[1]) != wire[4:]:
                        raise ValueError("different modified offer")
                    stop(g, 0x383458)
                    if g.command("c") != "W01":
                        raise ValueError("corrupted magic accepted")
                    route = ["0x524430", "0x383458"]
                else:
                    route = observe(
                        g, {"wire": wire[4:], "doc": doc}, "historical_document"
                    )

                if peer.recv(1) or child.wait(timeout=10) != 1:
                    raise ValueError("unexpected first flight")
    return chunks, route


def pair(elf, digest, client, tools):
    doc = ASSET.read_bytes()
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        wire, send = emitted(elf, digest, directory, tools, doc)
        recv, route = consumed(client, directory, tools[2], wire, doc)
        altered = {
            case: consumed(client, directory, tools[2], wire, doc, case)[1]
            for case in ("magic", "truncated")
        }
    return {
        "framed_bytes": len(wire),
        "frame_sha256": hashlib.sha256(wire).hexdigest(),
        "document_sha256": hashlib.sha256(doc).hexdigest(),
        "send_counts": send,
        "receive_counts": recv,
        "client_rejected_at": route,
        "altered_forwarding_rejections": altered,
    }
