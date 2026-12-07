#!/usr/bin/env python3
"""Observe candidate RoPE for 24 physical heads on finite synthetic projections."""

import argparse
import hashlib
import json
import struct
import tempfile
from pathlib import Path

from check_numerical import HERE, bind, require
from check_heads import source_table
from embedding_vectors import build_linked_runner
from embedding_breakpoint import command
from norm_call_vectors import case, f32, memory, reference, stop_at


def run(elf, clang, lld, qemu):
    proj = struct.pack(
        "<4096f", *[((i * 37 + (i // 128) * 7) % 193 - 96) / 32 for i in range(4096)]
    )
    weights = b"".join(
        struct.pack(
            "<H",
            int.from_bytes(struct.pack("<f", ((i * 11) % 127 - 63) / 32), "little")
            >> 16,
        )
        for i in range(256)
    )
    table = source_table()
    out = {}
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        dig, e, _ = bind(elf, d)
        pc = int(e["model_step"]["pc"], 16)
        (d / "projections.bin").write_bytes(proj)
        (d / "scales.bin").write_bytes(weights)
        runner = build_linked_runner(
            elf,
            d,
            clang,
            lld,
            {n: e[n] for n in ("model_step", "norm", "sqrtf")},
            (HERE / "rotary_vectors.S").read_text(),
            dig,
        )

        def visit(conn, model, pos, _):
            regs = stop_at(conn, pc + 0x1E4)
            require(regs[25] == 4200 and regs[26] == pos * 128, "bad position setup")
            # Inject only the BF16 format and continuation at the boundary
            # where the normal caller has completed Q/K/V multiplication.
            # Synthetic vectors and their two scales were prepared by the guest.
            allregs = bytearray.fromhex(command(conn, "g"))
            struct.pack_into("<Q", allregs, 22 * 8, 2)
            struct.pack_into("<Q", allregs, 32 * 8, pc + 0x780)
            require(
                command(conn, "G" + allregs.hex()) == "OK", "guest continuation failed"
            )
            end = stop_at(conn, pc + 0x1258)
            words = memory(conn, end[19] + 8296, len(proj))
            expected = bytearray()
            coef = struct.unpack_from("<128f", table, 512 * pos)
            for h in range(24):
                normalized = reference(
                    proj[h * 512 : (h + 1) * 512],
                    weights[:256] if h < 16 else weights[256:],
                )
                xs = struct.unpack("<128f", normalized)
                rot = [0.0] * 128
                for i in range(64):
                    sine, cosine = coef[2 * i : 2 * i + 2]
                    rot[i] = f32(f32(xs[i] * cosine) - f32(xs[i + 64] * sine))
                    rot[i + 64] = f32(f32(xs[i + 64] * cosine) + f32(xs[i] * sine))
                expected.extend(struct.pack("<128f", *rot))
            expected.extend(proj[24 * 512 :])
            require(
                words == expected
                and end[22] == 0
                and end[23] == 24680
                and end[25] == 2,
                "native head outputs or continuation registers",
            )
            out[f"{cpu}/{pos}"] = hashlib.sha256(words).hexdigest()

        for cpu in ("max", "cortex-a53"):
            for pos in (0, 17, 2047):
                with (d / "projections.bin").open("rb") as inp:
                    case([qemu, "-cpu", cpu, str(runner)], inp, pos, d, observer=visit)
    return {
        "elf_sha256": dig,
        "rotated_words": 6 * 3072,
        "preserved_value_words": 6 * 1024,
        "sha256": out,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
