"""Exchange records between the original responder and selected client in independent QEMU guests."""

import hashlib
import hmac
import json
import random
import socket
import subprocess
import tempfile
import time

from accepted_request_vectors import advance
from check_client_writer_vectors import LAYOUT as WRITER_LAYOUT
from check_client_writer_vectors import client, client_constants
from check_decoder import HERE, integration
from check_reader_shared_vectors import exchange
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from embedding_vectors import build_linked_runner
from kv_lifetime_machine import require
from norm_call_vectors import memory

STATIC = integration.ROOT / "experiments/static-sha256"
NAME = b"Noise_NK_25519_ChaChaPoly_SHA256"
BASE = bytes([9]) + bytes(31)
FIRST, SECOND, INSTALLED, REJECT = 0x3837C4, 0x384398, 0x3838E4, 0x383BC8


def digest(data):
    return hashlib.sha256(data).digest()


def hkdf(ck, ikm):
    prk = hmac.digest(ck, ikm, "sha256")
    t1 = hmac.digest(prk, b"\1", "sha256")
    return t1, hmac.digest(prk, t1 + b"\2", "sha256")


def flight(ck, h, scalar, peer):
    pub = exchange(scalar, BASE)
    mixed = digest(h + pub)
    ck, key = hkdf(ck, exchange(scalar, peer))
    tag = ChaCha20Poly1305(key).encrypt(bytes(12), b"", mixed)
    return ck, digest(mixed + tag), pub + tag


def invoke(qemu, cpu, guest, data):
    return subprocess.run(
        [qemu, "-cpu", cpu, guest],
        input=data,
        capture_output=True,
        check=True,
        timeout=20,
    ).stdout


def observe(qemu, cpu, guest, root, data, wire, positive, service_rejection=False):
    sock = root / "observer.sock"
    sock.unlink(missing_ok=True)
    with tempfile.TemporaryFile() as inp:
        inp.write(data)
        inp.seek(0)
        with subprocess.Popen(
            [qemu, "-cpu", cpu, "-g", str(sock), guest],
            stdin=inp,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        ) as proc:
            try:
                with socket.socket(socket.AF_UNIX) as conn:
                    conn.settimeout(12)
                    for _ in range(300):
                        try:
                            conn.connect(str(sock))
                            break
                        except (FileNotFoundError, ConnectionRefusedError):
                            time.sleep(0.01)
                    else:
                        raise TimeoutError("client observer")
                    if service_rejection:
                        args = advance(conn, 0xB06660)
                        output = args[0]
                        advance(conn, 0xB08AB8)
                        require(
                            memory(conn, output, 1) == bytes(1),
                            "service reader accepted changed first tag",
                        )
                        return b""
                    args = advance(conn, FIRST)
                    require(
                        memory(conn, args[31] + 0xB80 + 224, 48) == wire,
                        "client saved a different first flight",
                    )
                    args = advance(conn, SECOND)
                    require(
                        memory(conn, args[4], 48) == data[-48:],
                        "client decoded a different second flight",
                    )
                    stop = advance(
                        conn,
                        INSTALLED if positive else REJECT,
                        (REJECT,) if positive else (INSTALLED,),
                    )
                    return memory(conn, stop[31] + 0x1050, 64) if positive else b""
            finally:
                proc.kill()
                proc.wait()


def run(service, selected, root, clang, lld, qemu):
    service_entries = {
        key: json.loads(path.read_text())[key]
        for key, path in [
            ("build_responder", STATIC / "responder-initial-layout.json"),
            ("finish", HERE / "finished-channel-layout.json"),
        ]
    }
    layouts = {
        n: v
        for f in [
            *client.LAYOUTS,
            WRITER_LAYOUT,
            HERE / "responder-owner-client-layout.json",
        ]
        for n, v in json.loads(f.read_text()).items()
    }
    client_constants(selected.read_bytes(), layouts)

    def build(name, elf, entries, src, expected):
        p = root / name
        p.mkdir()
        return build_linked_runner(elf, p, clang, lld, entries, src, expected)

    server = build(
        "server",
        service,
        service_entries,
        (HERE / "responder_owner_service.S").read_text(),
        integration.prepare_reset.RECORDED,
    )
    orig = (STATIC / "client_initiate_record_vectors.S").read_text()
    first = build("first", selected, layouts, orig, client.client.IMAGE)
    prefix = orig[: orig.index("    add x0, x26, #1280")]
    prefix = (
        prefix.replace("sub sp, sp, #2, lsl #12", "sub sp, sp, #5, lsl #12")
        .replace("mov x26, sp", "add x26, sp, #3, lsl #12")
        .replace("#96", "#144")
    )
    require(0x382A44 + 0xD80 == FIRST, "wrong client second-flight cut")
    second = build(
        "second",
        selected,
        layouts,
        prefix
        + ".set client_second_flight,client_connect+0xd80\n"
        + (HERE / "responder_owner_client.S").read_text()
        + orig[orig.index("fill_random:") :],
        client.client.IMAGE,
    )
    rng = random.Random(2811218)
    results = []
    previous_reply = None
    for i in range(4):
        static, ephemeral, alice, binding = [rng.randbytes(32) for _ in range(4)]
        remote = exchange(static, BASE)
        pub = exchange(alice, BASE)
        h0 = digest(digest(NAME + binding) + remote)
        ck1, h1, w1 = flight(NAME, h0, alice, remote)
        ck2, _, w2 = flight(ck1, h1, ephemeral, pub)
        t1, t2 = hkdf(ck2, b"")
        # Verify both remote perspectives independently of the two guest outputs.
        require(
            exchange(static, pub) == exchange(alice, remote)
            and exchange(ephemeral, pub) == exchange(alice, exchange(ephemeral, BASE)),
            "reference shared value mismatch",
        )
        row = {
            "case": i,
            "first_wire_sha256": digest(w1).hex(),
            "second_wire_sha256": digest(w2).hex(),
            "client_send_sha256": digest(t1).hex(),
            "service_send_sha256": digest(t2).hex(),
            "profiles": [],
        }
        for cpu in ("max", "cortex-a53"):
            cinput = alice + remote + binding
            first_out = invoke(qemu, cpu, first, cinput)
            require(
                len(first_out) == 257 and first_out[:112] == w1 + ck1 + h1,
                "wrong client first packet or state",
            )
            s = static + remote + binding + ephemeral
            real_w1 = first_out[:48]
            ok = invoke(qemu, cpu, server, s + real_w1)
            require(
                len(ok) == 113 and ok == b"\1" + w2 + t2 + t1,
                "service rejected or returned wrong wire or keys",
            )
            observe(
                qemu,
                cpu,
                server,
                root,
                s + real_w1[:-1] + bytes([real_w1[-1] ^ 1]),
                real_w1,
                False,
                True,
            )
            real_w2 = ok[1:49]
            got = observe(qemu, cpu, second, root, cinput + real_w2, real_w1, True)
            require(
                got == ok[81:113] + ok[49:81] and got == t1 + t2,
                "paired traffic keys disagree",
            )
            observe(
                qemu,
                cpu,
                second,
                root,
                cinput + real_w2[:-1] + bytes([real_w2[-1] ^ 1]),
                real_w1,
                False,
            )
            if previous_reply is not None:
                observe(
                    qemu, cpu, second, root, cinput + previous_reply, real_w1, False
                )
            row["profiles"].append(cpu)
        previous_reply = w2
        results.append(row)
    return {
        "trials": results,
        "complete_pairs": 8,
        "changed_first_tag_rejections": 8,
        "changed_second_tag_rejections": 8,
        "other_session_reply_rejections": 6,
        "client_elf": client.client.IMAGE,
    }
