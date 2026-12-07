"""Compare the two native entry points with SEC 1 and independent prime-field arithmetic."""

import hashlib
from pathlib import Path
import subprocess
import tempfile

from dispatch import B, CLIENT, GX, GY, P, integration
from check_primitive_vectors import build_linked_runner

HERE = Path(__file__).resolve().parent
FIXTURE_SYMBOLS = (
    "__libc_start_main",
    "read",
    "write",
    "EC_GROUP_new_by_curve_name",
    "EC_POINT_new",
    "BN_CTX_new",
    "EC_POINT_oct2point",
    "EC_POINT_point2oct",
    "EC_GROUP_free",
    "EC_POINT_free",
    "BN_CTX_free",
    "ERR_clear_error",
)
CANONICAL = "_RNvNtCsbSgeWSRvq5_17confined_boundary14p384_signature15canonical_point"


def be(n):
    return n.to_bytes(48, "big")


def expected(raw):
    n = len(raw)
    tag = raw[0] if n else None
    x = int.from_bytes(raw[1:49], "big")
    y = int.from_bytes(raw[49:97], "big")
    application = (n == 49 and tag in (2, 3) and x < P) or (n == 97 and tag == 4 and x < P and y < P)
    result = b""
    if n == 1 and tag == 0:
        result = b"\0"
    elif n in (49, 97) and x < P:
        rhs = (x**3 - 3 * x + B) % P
        if n == 49 and tag in (2, 3):
            y = pow(rhs, (P + 1) // 4, P)
            if y & 1 != tag & 1:
                y = (-y) % P
            if y * y % P == rhs and y & 1 == tag & 1:
                result = b"\x04" + be(x) + be(y)
        elif n == 97 and tag in (4, 6, 7) and y < P and y * y % P == rhs:
            if tag == 4 or y & 1 == tag & 1:
                result = b"\x04" + be(x) + be(y)
    return bytes((int(application), int(bool(result)), len(result))) + result.ljust(97, b"\0")


def inputs():
    for tag in range(256):
        slot = bytes([tag]) + be(GX) + be(GY) + b"\x11\x22"
        for n in (0, 1, 48, 49, 50, 96, 97, 98):
            yield slot[:n]
    for coord in (0, 1, P - 1, P, P + 1, 2**384 - 1):
        for tag in (2, 3):
            yield bytes([tag]) + be(coord)
        for tag in (4, 6, 7):
            yield bytes([tag]) + be(GX) + be(coord)
            yield bytes([tag]) + be(coord) + be(GY)
    for tag in (4, 6, 7):
        yield bytes([tag]) + be(GX) + be(P - GY)
    for i in range(16):
        x = int.from_bytes(hashlib.sha384(f"SEC 1 public fixture {i}".encode()).digest(), "big")
        for tag in (2, 3):
            yield bytes([tag]) + be(x)


def public(elf, images, clang, lld, qemu):
    data = elf.read_bytes()
    symbols, _ = integration.native.elf.machine.symbols(data)
    entries = {}
    for name in (*FIXTURE_SYMBOLS, CANONICAL):
        (row,) = [v for v in symbols if v["symbol"] == name]
        pc, size = row["address"], row["size"]
        code = integration.native.elf._linked_data(data, pc, size, 5)
        if name in images and (pc, code) != images[name]:
            raise ValueError("fixture and symbolic checker selected different bytes")
        label = {"__libc_start_main": "libc_start", CANONICAL: "application_encoding"}.get(name, name)
        entries[label] = {
            "symbol": name,
            "pc": hex(pc),
            "bytes": size,
            "sha256": hashlib.sha256(code).hexdigest(),
        }
    cases = list(dict.fromkeys(inputs()))
    packet = b"".join(bytes([len(raw)]) + raw.ljust(99, b"\0") for raw in cases)
    observations = [expected(raw) for raw in cases]
    want = b"".join(observations)
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        asm = base / "fixture.s"
        subprocess.run(
            [
                clang,
                "-target",
                "aarch64-linux",
                "-ffreestanding",
                "-Os",
                "-fno-stack-protector",
                "-fno-asynchronous-unwind-tables",
                "-S",
                str(HERE / "public.c"),
                "-o",
                str(asm),
            ],
            check=True,
        )
        # Freestanding clang can emit a call to memset for the output buffer.
        (row,) = [v for v in symbols if v["symbol"] == "memset"]
        code = integration.native.elf._linked_data(data, row["address"], row["size"], 5)
        entries["memset"] = {
            "symbol": "memset",
            "pc": hex(row["address"]),
            "bytes": len(code),
            "sha256": hashlib.sha256(code).hexdigest(),
        }
        start = (HERE.parent / "client-p384/fixture.S").read_text().split("run_case:\n")[0]
        runner = build_linked_runner(elf, base, clang, lld, entries, start + asm.read_text(), CLIENT)
        for cpu in ("max", "cortex-a53"):
            result = subprocess.run(
                [qemu, "-cpu", cpu, str(runner)],
                input=packet,
                capture_output=True,
                timeout=120,
                check=True,
            )
            if result.stdout != want or result.stderr:
                index = next(
                    (
                        i
                        for i, goal in enumerate(observations)
                        if result.stdout[100 * i : 100 * i + 100] != goal
                    ),
                    None,
                )
                raise ValueError(f"{cpu}: failed public vector {index}")
    return {
        "cases_per_cpu": len(cases),
        "cpus": ["max", "cortex-a53"],
        "tag_values": 256,
        "native_successes_per_cpu": sum(row[1] for row in observations),
        "application_encodings_per_cpu": sum(row[0] for row in observations),
        "input_sha256": hashlib.sha256(packet).hexdigest(),
        "observations_sha256": hashlib.sha256(want).hexdigest(),
        "qemu": subprocess.check_output([qemu, "--version"], text=True).splitlines()[0],
        "entries": entries,
    }
