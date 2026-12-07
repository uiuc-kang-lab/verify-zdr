"""Read-only observation of the unchanged client on a real loopback TCP offer."""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import socket
import struct
import subprocess
import tempfile
import time

from approval import BIND, CONFIG, DEPLOY, NOISE, HERE, ROOT_ADDR, ROOT_SIZE
from wire_vectors import Guest

ROOT = HERE.parents[1]
ASSET = ROOT / "tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin"
ROOT_DER = ROOT / "tee/nitro/aws-root.der"
PCRS = [bytes([v]) * 48 for v in (1, 2, 3)]
KEY = hashlib.sha256(b"wire public bytes").digest()
FIELDS = [hashlib.sha256(bytes([i])).digest() for i in range(3)]
LIMITS = struct.pack(">II", 16392, 61440)
CONFIGURATION = hashlib.sha256(CONFIG + NOISE + LIMITS).digest()
DEPLOYMENT = b"".join(FIELDS) + CONFIGURATION


def head(major, n):
    if n < 24:
        return bytes([major << 5 | n])
    for i, width in enumerate((1, 2, 4, 8)):
        if n < 1 << (width * 8):
            return bytes([major << 5 | 24 + i]) + n.to_bytes(width, "big")
    raise ValueError(n)


def cbor(x):
    if x is None:
        return b"\xf6"
    if isinstance(x, bytes):
        return head(2, len(x)) + x
    if isinstance(x, str):
        return head(3, len(x)) + x.encode("ascii")
    if isinstance(x, int):
        return head(0, x)
    if isinstance(x, list):
        return head(4, len(x)) + b"".join(map(cbor, x))
    if isinstance(x, dict):
        return head(5, len(x)) + b"".join(cbor(k) + cbor(v) for k, v in x.items())
    raise TypeError(type(x))


def make_document(binding, now):
    # Use a well-formed document with the exact challenge binding. The historical
    # public leaf chain is expired and the changed payload has no valid signature.
    # The original trusted client must withhold approval for this offer.
    image = ASSET.read_bytes()
    certs = [
        image[start : start + size]
        for start, size in [
            (1583, 533),
            (2119, 707),
            (2829, 792),
            (3624, 644),
            (932, 638),
        ]
    ]
    payload = cbor(
        dict(
            module_id="fixture",
            timestamp=now,
            digest="SHA384",
            pcrs=dict(enumerate(PCRS)),
            certificate=certs[-1],
            cabundle=certs[:-1],
            user_data=binding,
            nonce=None,
            public_key=None,
        )
    )
    return cbor([bytes.fromhex("a1013822"), {}, payload, bytes(96)]), payload


def receive(sock, n):
    arr = bytearray()
    while len(arr) < n:
        b = sock.recv(n - len(arr))
        if not b:
            raise ValueError("truncated client challenge")
        arr += b
    return bytes(arr)


def serve(listener, kind, state):
    with listener.accept()[0] as peer:
        peer.settimeout(20)
        if receive(peer, 4) != struct.pack(">I", 32):
            raise ValueError("wrong public challenge length")
        challenge = receive(peer, 32)
        dep = (
            DEPLOYMENT
            if kind != "wrong_configuration"
            else DEPLOYMENT[:-1] + bytes([DEPLOYMENT[-1] ^ 1])
        )
        identity = hashlib.sha256(DEPLOY + dep).digest()
        binding = hashlib.sha256(BIND + NOISE + challenge + KEY + identity).digest()
        timestamp = int(time.time() * 1000) - (600000 if kind == "stale" else 0)
        doc, payload = make_document(binding, timestamp)
        if kind == "historical_document":
            doc = ASSET.read_bytes()
        offer = b"ZTO1" + KEY + dep + LIMITS + struct.pack(">I", len(doc)) + doc
        state.update(
            challenge=challenge, wire=offer, binding=binding, doc=doc, payload=payload
        )
        peer.sendall(struct.pack(">I", len(offer)) + offer)
        peer.shutdown(socket.SHUT_WR)
        if peer.recv(1):
            raise ValueError("client emitted bytes after rejected offer")


def memory(guest, addr, n):
    return b"".join(guest.memory(addr + i, min(512, n - i)) for i in range(0, n, 512))


def observe(guest, state, kind):
    points = [
        0x524430,
        0x523EEC,
        0x521AF0,
        0x382FAC,
        0x389894,
        0x3830AC,
        0x383440,
        0x383458,
        0x513BDC,
    ]
    for pc in points:
        guest.breakpoint(pc, True)
    route = []
    while len(route) < len(points):
        stop = guest.command("c")
        if stop.startswith("W"):
            break
        if not stop.startswith("T05"):
            raise ValueError("unexpected debugger stop " + stop)
        r = guest.registers()
        pc = r[32]
        if pc not in points or pc in route:
            raise ValueError(f"unexpected native client control {pc:#x}")
        guest.breakpoint(pc, False)
        route.append(pc)
        if pc == 0x524430:
            if memory(guest, r[0], r[1]) != state["wire"]:
                raise ValueError("wrong framed offer")
        elif pc == 0x523EEC:
            if memory(guest, r[0], r[1]) != state["doc"]:
                raise ValueError("wrong offered document")
        elif pc == 0x521AF0 and kind != "historical_document":
            if memory(guest, r[0], r[1]) != state["payload"]:
                raise ValueError("wrong COSE payload")
        elif pc == 0x382FAC and kind != "historical_document":
            if memory(guest, r[31] + 0xC40, 32) != state["binding"]:
                raise ValueError(
                    "parsed report_data differs from sent challenge binding"
                )
        elif pc == 0x389894:
            if (r[1], r[2]) != (ROOT_ADDR, ROOT_SIZE) or memory(
                guest, r[1], r[2]
            ) != ROOT_DER.read_bytes():
                raise ValueError("wrong production trust root")
        elif pc == 0x3830AC:
            if int.from_bytes(memory(guest, r[31] + 0xB80, 8), "little") != 0:
                raise ValueError("expired chain accepted")
        elif pc == 0x513BDC:
            raise ValueError("unexpected Noise initiation on rejected attestation")
    expected = {
        "wrong_configuration": [0x524430, 0x383458],
        "historical_document": [0x524430, 0x523EEC, 0x521AF0, 0x382FAC, 0x383458],
        "stale": [0x524430, 0x523EEC, 0x521AF0, 0x382FAC, 0x383440, 0x383458],
        "untrusted_current": [
            0x524430,
            0x523EEC,
            0x521AF0,
            0x382FAC,
            0x389894,
            0x3830AC,
            0x383440,
            0x383458,
        ],
    }[kind]
    if route != expected or stop != "W01":
        raise ValueError(f"{kind}: {list(map(hex, route))}, {stop}")
    return list(map(hex, route))


def run(client, qemu):
    config = dict(
        manifest=dict(
            version=1,
            executable_sha256=FIELDS[0].hex(),
            model_sha256=FIELDS[1].hex(),
            tokenizer_sha256=FIELDS[2].hex(),
            model_bytes=1192099840,
        ),
        **{"pcr" + str(i): v.hex() for i, v in enumerate(PCRS)},
    )
    results = {}
    for kind in [
        "wrong_configuration",
        "historical_document",
        "stale",
        "untrusted_current",
    ]:
        with (
            tempfile.TemporaryDirectory() as tmp,
            socket.socket() as listener,
            ThreadPoolExecutor(max_workers=1) as pool,
        ):
            path = Path(tmp)
            policy = path / "policy.json"
            policy.write_text(json.dumps(config))
            listener.bind(("127.0.0.1", 0))
            listener.listen(1)
            listener.settimeout(20)
            port = listener.getsockname()[1]
            endpoint = path / "observer.sock"
            state = {}
            with subprocess.Popen(
                [
                    qemu,
                    "-g",
                    str(endpoint),
                    str(client),
                    str(policy),
                    f"127.0.0.1:{port}",
                    "1",
                ],
                stdin=subprocess.DEVNULL,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.PIPE,
            ) as child:
                peer = pool.submit(serve, listener, kind, state)
                try:
                    limit = time.monotonic() + 10
                    while not endpoint.exists():
                        if child.poll() is not None or time.monotonic() > limit:
                            raise RuntimeError("QEMU failed to start")
                        time.sleep(0.02)
                    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as conn:
                        conn.settimeout(40)
                        conn.connect(str(endpoint))
                        with conn.makefile("rwb") as stream:
                            results[kind] = observe(Guest(stream), state, kind)
                    peer.result(timeout=10)
                    if child.wait(timeout=10) != 1:
                        raise ValueError("expected client rejection")
                finally:
                    if child.poll() is None:
                        child.kill()
    return results


def policy_cases(client, digest, layout, clang, lld, qemu):
    from wire_vectors import build_linked_runner

    with tempfile.TemporaryDirectory() as tmp:
        runner = build_linked_runner(
            client,
            Path(tmp),
            clang,
            lld,
            {"policy_gate": layout["policy_gate"]},
            (HERE / "policy_fixture.S").read_text(),
            digest,
        )
        subprocess.run([qemu, str(runner)], check=True, timeout=30)
    return {
        "matching_claims": 1,
        "single_byte_deployment_errors": 128,
        "single_byte_report_binding_errors": 32,
        "single_byte_measurement_errors": 32,
    }
