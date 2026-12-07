import hashlib
from pathlib import Path
import subprocess
import tempfile
from key_vectors import public_points, build_linked_runner
from dispatch import CLIENT, B, P

HERE = Path(__file__).resolve().parent
NAMES = (
    "read",
    "write",
    "EC_GROUP_new_by_curve_name",
    "EC_GROUP_get0_cofactor",
    "EC_KEY_get0_group",
    "EC_KEY_get0_public_key",
    "EC_KEY_get0_private_key",
    "BN_is_one",
    "EC_KEY_new",
    "EC_KEY_set_group",
    "EC_KEY_set_public_key",
    "EC_KEY_check_key",
    "EC_KEY_free",
    "EC_POINT_new",
    "EC_POINT_free",
    "EC_POINT_oct2point",
    "EC_POINT_get_affine_coordinates",
    "BN_new",
    "BN_free",
    "BN_bn2binpad",
    "BN_CTX_new",
    "BN_CTX_free",
    "EC_GROUP_free",
)


def native(args, images):
    entries = {}
    for n in (*NAMES, "__libc_start_main"):
        pc, data = images[n]
        entries["libc_start" if n == "__libc_start_main" else n] = dict(
            pc=hex(pc),
            symbol=n,
            bytes=len(data),
            sha256=hashlib.sha256(data).hexdigest(),
        )
    points = list(public_points())
    for x in (0, P - 1):
        y = pow((x**3 - 3 * x + B) % P, (P + 1) // 4, P)
        if (y * y - x**3 + 3 * x - B) % P:
            raise ValueError("point fixture")
        points.append(b"\x04" + x.to_bytes(48, "big") + y.to_bytes(48, "big"))
    feed = bytearray()
    want = bytearray()
    for pair in points:
        x, y = pair[1:49], pair[49:]
        for wire in (pair, bytes([2 + (y[-1] & 1)]) + x):
            feed += bytes([len(wire)]) + wire.ljust(97, b"\0")
            want += (
                bytes(
                    [(int.from_bytes(v, "big").bit_length() + 63) // 64 for v in (x, y)]
                )
                + x
                + y
            )
    with tempfile.TemporaryDirectory(dir=args.tmpdir, prefix="key-validate-") as temp:
        w = Path(temp)
        asm = w / "public.s"
        subprocess.run(
            [
                args.clang,
                "-target",
                "aarch64-linux",
                "-ffreestanding",
                "-Os",
                "-fno-stack-protector",
                "-fno-builtin",
                "-fno-vectorize",
                "-fno-slp-vectorize",
                "-fno-jump-tables",
                "-S",
                HERE / "public.c",
                "-o",
                asm,
            ],
            check=True,
        )
        pre, _ = (
            (HERE.parent / "client-p384/fixture.S").read_text().split("run_case:\n")
        )
        exe = build_linked_runner(
            args.elf, w, args.clang, args.lld, entries, pre + asm.read_text(), CLIENT
        )
        for cpu in ("max", "cortex-a53"):
            r = subprocess.run(
                [args.qemu, "-cpu", cpu, str(exe)],
                input=bytes(feed),
                capture_output=True,
                check=True,
                timeout=90,
            )
            if r.stdout != want:
                raise ValueError("native returned a different public point")
    return {
        "distinct_public_points": len(set(points)),
        "cases_per_cpu": 2 * len(points),
        "cpus": ["max", "cortex-a53"],
        "public_outputs_sha256": hashlib.sha256(want).hexdigest(),
    }
