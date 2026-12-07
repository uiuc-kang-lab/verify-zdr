#!/usr/bin/env python3
"""Check the exact linked workspace memcpy on the caller's two eight-modulo-sixteen pointers."""

import argparse
import hashlib
import json
from pathlib import Path
import struct
import tempfile
from capstone.arm64 import ARM64_OP_IMM, ARM64_OP_REG
from check_decoder import IMAGES, integration
from first_max_machine import decode
from kv_lifetime_machine import require
from prefill_machine import Stack

MASK = (1 << 64) - 1
DST, SRC, SIZE = 0x10368, 0x21458, 0x11050


def execute(program, start):
    # Express addresses modulo 2^64 as offsets from an arbitrary aligned SP.
    # Nonwrapping, disjoint mapped ranges are the caller's memory premises.
    require(DST + SIZE <= SRC and 64 <= DST, "workspace geometry")
    x = {f"x{i}": f"initial_x{i}" for i in range(31)}
    x.update(x0=Stack(DST), x1=Stack(SRC), x2=SIZE)
    out = {}
    read = set()
    visited = set()
    pc = start
    count = 0
    z = c = None
    while True:
        require(pc in program and count < 2 * SIZE, "memcpy did not return")
        ins = program[pc]
        visited.add(pc)
        count += 1
        pc += 4
        op = ins.mnemonic
        args = ins.operands

        def reg(i):
            n = ins.reg_name(args[i].reg)
            return {"fp": "x29", "lr": "x30"}.get(n, n)

        if op in ("add", "sub", "subs", "cmp"):
            i = int(op != "cmp")
            a = x[reg(i)]
            b = args[i + 1].imm if args[i + 1].type == ARM64_OP_IMM else x[reg(i + 1)]
            require(isinstance(b, int), "copy address used as a byte count")
            diff = b if op == "add" else -b
            if op in ("cmp", "subs"):
                require(isinstance(a, int), "copy branch depends on SP")
                c, z = a >= b, a == b
            if op != "cmp":
                x[reg(0)] = (
                    Stack(a.offset + diff)
                    if isinstance(a, Stack)
                    else (a + diff) & MASK
                )
        elif op == "and":
            a = x[reg(1)]
            mask = args[2].imm & MASK
            require(
                isinstance(a, Stack) and mask in (15, MASK ^ 15),
                "unsupported SP bitmask",
            )
            x[reg(0)] = (
                a.offset % 16 if mask == 15 else Stack(a.offset - (a.offset % 16))
            )
        elif op in ("b.hi", "b.ls"):
            require(c is not None and z is not None, "undefined flags")
            if (c and not z) == (op == "b.hi"):
                pc = args[0].imm
        elif op in ("ldp", "stp"):
            m = args[2].mem
            base = ins.reg_name(m.base)
            require(
                isinstance(x[base], Stack) and not m.index, "unexpected pair addressing"
            )
            address = x[base].offset + m.disp
            for j in (0, 1):
                a = address + 8 * j
                if op == "ldp":
                    require(SRC <= a and a + 8 <= SRC + SIZE, "read outside source")
                    labels = tuple(range(a - SRC, a - SRC + 8))
                    x[reg(j)] = labels
                    read.update(labels)
                else:
                    require(
                        DST <= a and a + 8 <= DST + SIZE, "write outside destination"
                    )
                    labels = x[reg(j)]
                    require(
                        isinstance(labels, tuple) and len(labels) == 8,
                        "not copied source bytes",
                    )
                    out.update(zip(range(a - DST, a - DST + 8), labels, strict=True))
            if ins.writeback:
                x[base] = Stack(address)
        elif op == "ret":
            require(
                not args or args[0].type == ARM64_OP_REG and reg(0) == "x30",
                "changed return register",
            )
            require(x["x30"] == "initial_x30", "changed link")
            break
        else:
            raise ValueError("unsupported workspace copy instruction " + op)
    return {
        "exact_bytes": out == {i: i for i in range(SIZE)},
        "exact_read_extent": read == set(range(SIZE)),
        "dst_and_caller_bank": x["x0"] == Stack(DST)
        and all(x[f"x{i}"] == f"initial_x{i}" for i in range(18, 31)),
        "instructions": count,
        "distinct_instructions": len(visited),
    }


def run(elf):
    sha = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(sha in IMAGES, "unknown ELF")
    layout = json.loads(integration.LAYOUT.read_bytes())["memcpy"]
    with tempfile.TemporaryDirectory() as d:
        d = Path(d)
        integration.bind_code(elf, d, sha, {"memcpy": layout})
        b = (d / "memcpy.bin").read_bytes()
    start = int(layout["pc"], 16)
    result = execute(decode(b, start), start)
    require(
        all(
            result[k]
            for k in ("exact_bytes", "exact_read_extent", "dst_and_caller_bank")
        ),
        "incorrect workspace copy",
    )
    changed = bytearray(b)
    word = struct.unpack_from("<I", changed, 304)[0]
    require(word & 31 == 6, "stale copy mutation")
    struct.pack_into("<I", changed, 304, (word & ~31) | 8)
    mutant = execute(decode(changed, start), start)
    require(
        not mutant["exact_bytes"] and mutant["exact_read_extent"],
        "undetected copy misplacement",
    )
    return {
        "elf_sha256": sha,
        "common_copy_results": {
            "symbol": layout,
            "dst_offset": DST,
            "src_offset": SRC,
            "bytes": SIZE,
            "original": result,
            "wrong_pair_detected": True,
        },
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    args = p.parse_args()
    print(json.dumps(run(args.elf), indent=2))
