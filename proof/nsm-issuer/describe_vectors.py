"""Inject raw CBOR at the real first ioctl and inspect the returned owned fields."""

import hashlib
import json
import socket
import struct
import subprocess
import tempfile
import time
from pathlib import Path

from describe_reply import RETURN, reply_bytes
from probe_execution import OPENAT, PROBE
from request_execution import SVC
from response_vectors import write_memory
from wire_vectors import HERE, Guest, build_linked_runner


def cases():
    out = []

    def append(name, module, versions, pcrs, locked=(), digest="SHA384"):
        wire, off = reply_bytes(module, versions, pcrs, digest, locked)
        fields = (module, versions, pcrs, locked, digest)
        good = bool(module) and pcrs >= 3 and digest == "SHA384"
        out.append((name, wire, fields, good))
        return wire, off, fields

    append("canonical-minimum", "abcdefgh", (0, 1, 23), 3)
    base, off, fields = append("canonical-locked", "n" * 36, (1, 2, 3), 32, (0, 1, 2))
    append("canonical-u16-maximum", "abcdefgh", (23, 0, 17), 65535)
    append("UTF8-and-mixed-version-widths", "Nitro✓é", (255, 256, 65535), 32, (0, 3, 9))
    # The ID is present in the repository's real AWS attestation fixture.
    # Other fields are constructed solely for this DescribeNSM response.
    sample_id = "i-0f6f8b2fe86b3853c-enc018728132a5a6b2c"
    sample = (
        HERE.parents[1] / "tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin"
    )
    if sample_id.encode() not in sample.read_bytes():
        raise ValueError("missing AWS sample module ID")
    append("sample-module-id", sample_id, (1, 0, 0), 32, tuple(range(11)))
    append("empty-module", "", (0, 0, 0), 32)
    append("few-pcrs", "abcdefgh", (1, 0, 0), 2)
    append("SHA256", "abcdefgh", (1, 0, 0), 32, digest="SHA256")
    append("SHA512", "abcdefgh", (1, 0, 0), 32, digest="SHA512")
    # Keep semantic acceptance independent of the deterministic encoder profile.
    i = off["max_pcrs"]
    out.append(
        (
            "nonminimal-CBOR-integer",
            base[:i] + b"\x19\x00\x20" + base[i + 2 :],
            fields,
            True,
        )
    )
    head, digest_field = b"\xa1\x6bDescribeNSM\xa7", b"\x66digest\x66SHA384"
    if not base.startswith(head + digest_field):
        raise ValueError("unexpected deterministic map order")
    out.append(
        (
            "reordered-CBOR-map",
            head + base[len(head + digest_field) :] + digest_field,
            fields,
            True,
        )
    )
    after_variant = len(head) - 1
    duplicate = base[:after_variant] + b"\xa8" + base[len(head) :] + digest_field
    module, (major, minor, patch), maximum, locked, digest = fields
    equivalent_json = json.dumps(
        {
            "DescribeNSM": {
                "module_id": module,
                "digest": digest,
                "max_pcrs": maximum,
                "locked_pcrs": locked,
                "version_major": major,
                "version_minor": minor,
                "version_patch": patch,
            }
        }
    ).encode()
    out.extend(
        [
            ("trailing-byte", base + b"\x00", None, False),
            ("duplicate-field", duplicate, None, False),
            ("truncation", base[:-1], None, False),
            (
                "invalid-UTF8",
                base.replace(b"n" * 36, b"\xff" + b"n" * 35, 1),
                None,
                False,
            ),
            (
                "missing-required-field",
                base.replace(b"version_major", b"version_other", 1),
                None,
                False,
            ),
            (
                "JSON",
                equivalent_json,
                None,
                False,
            ),
        ]
    )
    return out


def replace_result(g, value, next_pc):
    bank = bytearray.fromhex(g.command("g"))
    struct.pack_into("<Q", bank, 0, value)
    struct.pack_into("<Q", bank, 32 * 8, next_pc)
    if g.command("G" + bank.hex()) != "OK":
        raise ValueError("cannot inject syscall return")


def observe(g, wire, fields, success):
    def stop(options):
        for pc in options:
            g.breakpoint(pc, True)
        g.stopped("c")
        regs = g.registers()
        if regs[32] not in options:
            raise ValueError(f"unexpected fixture stop {regs[32]:#x}")
        for pc in options:
            g.breakpoint(pc, False)
        return regs

    start = stop([PROBE])
    r = stop(OPENAT)
    if (r[8], r[0], r[2], r[3], g.memory(r[1], 9)) != (
        56,
        2**64 - 100,
        0xA0002,
        0,
        b"/dev/nsm\0",
    ):
        raise ValueError("unexpected device open")
    replace_result(g, 37, r[32] + 4)
    r = stop([0xB86B3C])
    if (r[8], r[0], r[1], r[2]) != (25, 37, 2, 1):
        raise ValueError("unexpected fcntl")
    replace_result(g, 0, r[32] + 4)
    r = stop([SVC])
    req, n, resp, cap = struct.unpack("<4Q", g.memory(r[2], 32))
    if (r[8], r[0], r[1], n, g.memory(req, n), cap) != (
        29,
        37,
        0xFFFFFFFFC0200A00,
        12,
        b"\x6bDescribeNSM",
        12288,
    ):
        raise ValueError("unexpected first NSM request")
    write_memory(g, resp, wire)
    write_memory(g, r[2] + 24, struct.pack("<Q", len(wire)))
    replace_result(g, 0, SVC + 4)
    r = stop([RETURN])
    if fields is not None:
        module, versions, pcrs, locked, digest = fields
        val = g.memory(r[31], 64)
        cap, pointer, n = struct.unpack_from("<3Q", val)
        root, height, count = struct.unpack_from("<3Q", val, 24)
        if (
            n > cap
            or n != len(module.encode())
            or (
                n
                and (pointer in (resp, req) or g.memory(pointer, n) != module.encode())
            )
            or struct.unpack_from("<I", val, 48)[0]
            != ("SHA256", "SHA384", "SHA512").index(digest)
            or struct.unpack_from("<4H", val, 52) != (*versions, pcrs)
            or count != len(locked)
        ):
            raise ValueError("wrong decoded module, digest, versions or PCR count")
        if locked:
            if (
                not root
                or height
                or struct.unpack("<H", g.memory(root + 10, 2))[0] != count
                or struct.unpack("<" + "H" * count, g.memory(root + 12, 2 * count))
                != locked
            ):
                raise ValueError("wrong owned PCR keys")
        elif root:
            raise ValueError("empty set has a root")
    if not success:
        r = stop([0xB8FBCC])
        if r[0] != 37:
            raise ValueError("closing a different descriptor")
        r = stop(OPENAT)
        if (r[8], r[0]) != (57, 37):
            raise ValueError("unexpected close syscall")
        replace_result(g, 0, r[32] + 4)
    epilogue = 0xB137C4 if success else 0xB13844
    r = stop([epilogue])
    if (r[0], r[31], r[19:31]) != (
        37 if success else 0x200000013,
        start[31],
        start[19:31],
    ):
        raise ValueError("unexpected Nsm::open result or frame")
    status = "W00" if success else "W01"
    if g.command("c") != status:
        raise ValueError("unexpected guest status")


def run(elf, identity, clang, lld, qemu):
    lifecycle = json.loads(
        (HERE.parent / "machine/lifecycle/receipt.json").read_bytes()
    )["each_image"]["symbols"]["probe"].copy()
    lifecycle["bytes"] = lifecycle.pop("size")
    layout = {
        "nsm_open": lifecycle,
        "libc_start": json.loads((HERE / "wire-layout.json").read_bytes())[
            "nsm_libc_start"
        ],
    }
    results = {}
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        exe = build_linked_runner(
            elf,
            folder,
            clang,
            lld,
            layout,
            (HERE / "describe_fixture.S").read_text(),
            identity,
        )
        for index, (case, wire, fields, success) in enumerate(cases()):
            endpoint = folder / f"g{index}.sock"
            with subprocess.Popen([qemu, "-g", str(endpoint), str(exe)]) as child:
                try:
                    deadline = time.monotonic() + 20
                    while not endpoint.exists():
                        if child.poll() is not None or time.monotonic() >= deadline:
                            raise RuntimeError("guest unavailable")
                        time.sleep(0.02)
                    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as conn:
                        conn.settimeout(30)
                        conn.connect(str(endpoint))
                        with conn.makefile("rwb") as stream:
                            observe(Guest(stream), wire, fields, success)
                    if child.wait(timeout=15) != int(not success):
                        raise ValueError("guest returned incorrect status")
                finally:
                    if child.poll() is None:
                        child.kill()
            results[case] = {
                "accepted": success,
                "wire_bytes": len(wire),
                "sha256": hashlib.sha256(wire).hexdigest(),
            }
    return results
