#!/usr/bin/env python3
"""Test every destination alignment modulo 64 in the selected native memset."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

from check_decoder import HERE, bound, integration
from check_primitive_vectors import build_linked_runner


def run(artifact, clang, lld, qemu):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        digest, _, _ = bound(artifact, work)
        layout = json.loads(integration.LAYOUT.read_text())["memset"]
        asm = work / "harness.s"
        subprocess.run([clang, "-target", "aarch64-linux", "-ffreestanding", "-fno-builtin",
                        "-fno-stack-protector", "-Os", "-S", str(HERE / "large_zero_fixture.c"),
                        "-o", str(asm)], check=True)
        entry = ".text\n.global _start\n_start:\n bl run_zero_cases\n mov x8,#93\n svc #0\n"
        runner = build_linked_runner(artifact, work, clang, lld, {"linked_fill": layout},
                                     entry + asm.read_text(), digest)
        trace = work / "guest.log"
        profiles = {}
        for cpu, selected in (("max", 0xb8d48c), ("cortex-a53",0xb8d458)):
            subprocess.run([qemu, "-cpu", cpu, "-d", "exec,nochain", "-dfilter",
                            "0xb8d458+4,0xb8d48c+4", "-D", str(trace), str(runner)],
                           capture_output=True, timeout=60, check=True)
            visited = [int(v, 16) for v in re.findall(r"\[[0-9a-f]+/([0-9a-f]+)/",trace.read_text())]
            if visited != [selected]*320:
                raise ValueError(f"expected 320 native clear entries for {cpu}")
            profiles[cpu] = {"cases": len(visited), "native_path_entry": hex(selected)}
        return {"elf_sha256": digest, "profiles": profiles}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    args = p.parse_args()
    print(json.dumps(run(args.elf, args.clang, args.lld, args.qemu), indent=2))
