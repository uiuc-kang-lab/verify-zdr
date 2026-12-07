"""Check decoder outputs on fresh real heap objects in the same ELF."""

import hashlib
import subprocess
import tempfile
from pathlib import Path

from check_primitive_vectors import build_linked_runner
from dispatch import CLIENT, GX, GY, P, integration

HERE = Path(__file__).resolve().parent
FIXTURE = (
    "EC_GROUP_new_by_curve_name",
    "BN_CTX_new",
    "EC_POINT_new",
    "EC_KEY_new",
    "EC_KEY_set_group",
    "EC_POINT_oct2point",
    "EC_KEY_set_public_key",
    "EC_KEY_check_key",
    "EC_KEY_get0_public_key",
    "EC_POINT_set_to_infinity",
    "EC_POINT_point2oct",
    "EC_POINT_free",
    "EC_KEY_free",
    "read",
    "write",
    "__libc_start_main",
)


def public_points():
    x, y = GX, GY
    out = []
    for i in range(1, 18):
        if i in (1, 2, 3, 7, 17):
            for ordinate in (y, P - y):
                out.append(b"\x04" + x.to_bytes(48, "big") + ordinate.to_bytes(48, "big"))
        slope = (((3 * x * x - 3) * pow(2 * y, -1, P)) if i == 1 else ((y - GY) * pow(x - GX, -1, P))) % P
        nx = (slope * slope - GX - x) % P
        x, y = nx, (slope * (x - nx) - y) % P
    return out


def run(elf, args):
    data = elf.read_bytes()
    reader = integration.native.elf
    symbols, _ = reader.machine.symbols(data)
    entries = {}
    for name in FIXTURE:
        (row,) = [r for r in symbols if r["symbol"] == name]
        pc, n = row["address"], row["size"]
        entries["libc_start" if name == "__libc_start_main" else name] = {
            "symbol": name,
            "pc": hex(pc),
            "bytes": n,
            "sha256": hashlib.sha256(reader._linked_data(data, pc, n, 5)).hexdigest(),
        }
    points = public_points()
    with tempfile.TemporaryDirectory(dir=args.tmpdir) as temp:
        work = Path(temp)
        asm = work / "fixture.s"
        subprocess.run(
            [
                args.clang,
                "-target",
                "aarch64-linux",
                "-ffreestanding",
                "-fno-stack-protector",
                "-fno-asynchronous-unwind-tables",
                "-Os",
                "-S",
                HERE / "public.c",
                "-o",
                asm,
            ],
            check=True,
        )
        start, _ = (HERE.parent / "client-p384/fixture.S").read_text().split("run_case:\n")
        exe = build_linked_runner(elf, work, args.clang, args.lld, entries, start + asm.read_text(), CLIENT)
        result = {}
        for cpu in ("max", "cortex-a53"):
            rows = subprocess.run(
                [args.qemu, "-cpu", cpu, exe],
                input=b"".join(points),
                capture_output=True,
                timeout=60,
                check=True,
            ).stdout
            if len(rows) != 108 * len(points):
                raise ValueError("incomplete public-key fixture")
            metadata = set()
            for i, point in enumerate(points):
                row = rows[108 * i : 108 * i + 108]
                if row[11:] != point or row[9:11] != b"\x01\x01":
                    raise ValueError("the detached key did not retain the checked affine point")
                for j in range(0, 9, 3):
                    if row[j + 1] or not 0 <= row[j] <= 6 or row[j + 2] != row[j]:
                        raise ValueError("different ordinary BN_copy input on fixture")
                metadata.add((row[0], row[3], row[6]))
            result[cpu] = {
                "points": len(points),
                "observed_tops": sorted(metadata),
                "observations_sha256": hashlib.sha256(rows).hexdigest(),
            }
        return result
