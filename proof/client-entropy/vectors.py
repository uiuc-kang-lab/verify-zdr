#!/usr/bin/env python3
"""Exercise both client callers and OS backends using their original linked bytes."""
import argparse
from pathlib import Path
import json
import subprocess
import tempfile

from check_rng import HERE, CLIENT, adr
from check_primitive_vectors import build_linked_runner


def run(elf, clang, lld, qemu):
    layout = json.loads((HERE/"layout.json").read_text())
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        # Resolve the cached fallback FD from the exact ADR in the bound image.
        from check_rng import integration
        data = integration.bind_code(elf, work, CLIENT, layout)
        s = layout["file_fill"]
        pc = int(s["pc"],16)
        image = pc, integration.native.elf._linked_data(data, pc, s["bytes"], 5)
        cached = adr(image, 0x51770c, 8)
        source = f".equ cached_fd, {cached:#x}\n" + (HERE/"vectors.S").read_text()
        runner = build_linked_runner(elf, work, clang, lld, layout, source, CLIENT)

        def check(mode, steps, want_ok, trailer=b""):
            header = bytes([mode]) + bytes(n % 256 for n in steps).ljust(64,b"\0")
            r = subprocess.run([qemu,str(runner)], input=header+trailer, capture_output=True, check=True, timeout=10)
            result = r.stdout
            expected_calls = 0 if mode >= 3 else len(steps)
            if len(result) != 34 or tuple(result[:2]) != (want_ok, expected_calls):
                raise ValueError(f"wrong status/call count for mode {mode}, {steps}: {result.hex()}")
            if mode <= 3 and want_ok and result[2:] != (trailer if mode == 3 else bytes(range(32))):
                raise ValueError("success returned bytes other than the OS payload")
            if not want_ok and mode == 2 and result[2:] != bytes([201])*32:
                raise ValueError("failed ephemeral generation modified the output payload")

        count=0
        for mode in range(3):
            for steps in [[32], [1]*32, [-1,12,-1,20], *([n,32-n] for n in range(1,32))]:
                check(mode,steps,True)
                count+=1
            for bad in [0,33,-2,-3]:
                for prefix in [[], [3], [-1,7]]:
                    check(mode,prefix+[bad],False)
                    count+=1
        for data in [bytes(range(32)), bytes(reversed(range(32)))]:
            check(3,[],True,data)
            count+=1
        for n in [0,1,17,31]:
            check(3,[],False,bytes(range(n)))
            count+=1
        for mode in (4,5,6):
            # Genuine initial lookup and OS-backed fill. Quality is external.
            check(mode,[],True)
            count+=1
        return count


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf",type=Path)
    p.add_argument("--clang",default="clang")
    p.add_argument("--lld",default="ld.lld")
    p.add_argument("--qemu",default="qemu-aarch64")
    args=p.parse_args()
    print(f"{run(args.elf,args.clang,args.lld,args.qemu)} linked ARM64 cases passed")
