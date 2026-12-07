"""Exercise the unchanged setter on SEC 2, archived and boundary field points."""

import hashlib
from pathlib import Path
import subprocess
import tempfile

from dispatch import B, GX, GY, P
from vectors import historical_signatures

NAMES = (
    "EC_GROUP_new_by_curve_name",
    "EC_GROUP_free",
    "EC_POINT_new",
    "EC_POINT_free",
    "BN_CTX_new",
    "BN_CTX_free",
    "BN_bin2bn",
    "BN_bn2binpad",
    "BN_free",
    "EC_POINT_set_affine_coordinates",
    "EC_POINT_is_on_curve",
    "EC_POINT_point2oct",
    "read",
    "write",
)


def replay(args, root, entries, builder, client):
    here = Path(__file__).resolve().parent

    def point(x, y):
        if (y * y - x * x * x + 3 * x - B) % P:
            raise ValueError("fixture outside selected curve")
        return b"\x04" + x.to_bytes(48, "big") + y.to_bytes(48, "big")

    fixtures = {
        "SEC2 generator": point(GX, GY),
        "negative generator": point(GX, P - GY),
    }
    for label, x in (
        ("zero X", 0),
        ("small X", 1),
        ("upper X", P - 1),
        ("near upper X", P - 2),
    ):
        rhs = (x**3 - 3 * x + B) % P
        y = pow(rhs, (P + 1) // 4, P)
        if y * y % P == rhs:
            fixtures[label] = point(x, y)
    for i, (wire, _, _) in enumerate(historical_signatures()):
        fixtures[f"archived public key {i}"] = wire
    want = bytearray()
    for raw in fixtures.values():
        x, y = (int.from_bytes(raw[i : i + 48], "big") for i in (1, 49))
        if point(x, y) != raw:
            raise ValueError("archived point format")
        for coordinate in (x, y, 1):
            encoded = coordinate * (1 << 384) % P
            want += bytes([(encoded.bit_length() + 63) // 64]) + encoded.to_bytes(
                48, "big"
            )
        want += b"\x01" + raw
    links = {name: entries[name] for name in NAMES}
    links["libc_start"] = entries["__libc_start_main"]
    with tempfile.TemporaryDirectory(dir=args.tmpdir, prefix="setter-") as tmp:
        work = Path(tmp)
        asm = work / "fixture.s"
        subprocess.run(
            [
                args.clang,
                "-target",
                "aarch64-linux",
                "-ffreestanding",
                "-Os",
                "-fno-stack-protector",
                "-fno-asynchronous-unwind-tables",
                "-fno-vectorize",
                "-fno-slp-vectorize",
                "-fno-jump-tables",
                "-S",
                here / "public.c",
                "-o",
                asm,
            ],
            check=True,
        )
        pre, _ = (root / "proof/client-p384/fixture.S").read_text().split("run_case:\n")
        elf = builder(
            args.elf, work, args.clang, args.lld, links, pre + asm.read_text(), client
        )
        for cpu in ("max", "cortex-a53"):
            result = subprocess.run(
                [args.qemu, "-cpu", cpu, str(elf)],
                input=b"".join(fixtures.values()),
                capture_output=True,
                check=True,
                timeout=90,
            )
            if result.stdout != want:
                raise ValueError("stored coordinates, curve status or encoding differ")
    return {
        "profiles": ["max", "cortex-a53"],
        "ordinary_points": list(fixtures),
        "cases_per_profile": len(fixtures),
        "public_output_sha256": hashlib.sha256(want).hexdigest(),
    }
