"""Bind reported IFUNC alternatives and RELRO offsets to the pinned framed executable."""
import argparse
from hashlib import sha256
import re
import struct
import subprocess
from pathlib import Path
from report import MEMPCPY, STRCHRNUL

HERE = Path(__file__).resolve().parent
CLIENT = "f9550dd6511e341c7745272b60d0467ba2779dbeb10ab2cd2663ff69d57933be"


def check(path):
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != CLIENT:
        raise ValueError("different enrolled framed client")
    phoff, = struct.unpack_from("<Q", raw, 32)
    stride, count = struct.unpack_from("<HH", raw, 54)
    segments = [struct.unpack_from("<II6Q", raw, phoff + i*stride) for i in range(count)]
    lo, hi = [(addr, addr + size) for kind, _, _, addr, _, _, size, _ in segments if kind == 0x6474e552][0]
    for slot in (0xeacb80, 0xeacb90, 0xeaaac0, 0xeaaab8):
        if not lo <= slot <= hi-8:
            raise ValueError("resolver slot or rseq descriptor outside pinned RELRO range")
    symbols = {name: int(pc, 16) for pc, name in re.findall(r"^(\w+) \w (\S+)$",
               subprocess.check_output(["nm", "-n", path], text=True), re.M)}
    if (symbols["__GI___rseq_offset"], symbols["__GI___rseq_size"]) != (0xeaaac0, 0xeaaab8):
        raise ValueError("different loader rseq descriptors")
    relocations = subprocess.check_output(["readelf", "-rW", path], text=True)
    for addr, name in ((0xeacb80, "mempcpy"), (0xeacb90, "strchrnul")):
        if not re.search(rf"^0*{addr:x}\s+\w+\s+R_X86_64_IRELATIVE\s+{symbols[name]:x}$", relocations, re.M):
            raise ValueError("different enrolled IFUNC resolver")
    source = (HERE / "observe.h").read_text()
    for table, names, prefix in (("copies", MEMPCPY, "__mempcpy_"), ("searches", STRCHRNUL, "__strchrnul_")):
        text = re.search(table + r"\[\]=\{([^}]+)\}", source)[1]
        got = [int(x, 16) for x in text.split(",")]
        expected = []
        for name in names[1:]:
            symbol = prefix + name
            if table == "copies" and name != "avx512_no_vzeroupper":
                first, sep, rest = name.partition("_")
                symbol = prefix + first + "_unaligned" + sep + rest
            expected.append(symbols[symbol])
        if got != expected:
            raise ValueError("different native implementation category")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    check(parser.parse_args().client)
    print("Pinned resolver slots, implementations and rseq metadata verified")
