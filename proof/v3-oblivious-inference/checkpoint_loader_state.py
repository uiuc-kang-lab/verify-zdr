"""Read public loader metadata at main in our freshly spawned pinned client."""
import argparse
import json
import os
from pathlib import Path
import struct
import signal

from startup_count_grants import CONT, TRACEME, hwbreak, image_fd, ip, ptrace, quiesce, require, trap

FIELDS = Path(__file__).with_name("checkpoint-loader-fields.json")
MAIN = 0xa7a1f0
MAP = 0xeb4c40
VDSO_MAP = 0x59000000
VDSO = 0x58000000


def observe(path,check_rseq=False):
    fd = image_fd(path)
    child = os.fork()
    if child == 0:
        try:
            ptrace(TRACEME, 0)
            os.kill(os.getpid(), signal.SIGSTOP)
            os.execve(fd, ["/opt/v3/nitro-framed-client"], {})
        finally:
            os._exit(120)
    try:
        base = quiesce(child, fd)
        hwbreak(child, 0, base+MAIN)
        hwbreak(child, 7, 1)
        ptrace(CONT, child)
        trap(child, 4)
        require(ip(child) == base+MAIN, "different first main instruction")
        with open(f"/proc/{child}/mem", "rb", buffering=0) as mem:
            def word(addr, width):
                raw = os.pread(mem.fileno(), width, addr)
                require(len(raw)==width, "partial loader field")
                return int.from_bytes(raw, "little")
            aux = Path(f"/proc/{child}/auxv").read_bytes()
            vdso = dict(struct.iter_unpack("=QQ",aux))[33]
            next_map = word(base+MAP+24,8)
            require(next_map and next_map != base+MAP, "missing second map")
            words = []
            def field(address, width, kind="scalar"):
                actual = base+address
                if address >= VDSO_MAP:
                    actual = next_map+address-VDSO_MAP
                val = word(actual,width)
                if kind=="main":
                    val -= base
                elif kind=="map":
                    require(val==next_map, "unexpected second map pointer")
                    val = VDSO_MAP
                elif kind=="vdso":
                    val = val-vdso+VDSO
                words.append((address,width,val))
                return val
            require(field(0xeb4b68,8)==1 and field(0xeb4ba0,8,"main")==MAP and
                    field(0xeb4ba8,4)==2, "unexpected loader namespace")
            require(field(MAP+24,8,"map")==VDSO_MAP and field(VDSO_MAP+24,8)==0
                    and field(VDSO_MAP,8,"vdso")==VDSO, "unexpected loaded objects")
            for offset in (0x390,0x398):
                require(field(MAP+offset,8)==0, "different main mapped interval")
            require(field(VDSO_MAP+0x390,8,"vdso")==VDSO and
                    VDSO < field(VDSO_MAP+0x398,8,"vdso") <= VDSO+0x10000, "unexpected vDSO interval")
            require(field(MAP+0x3c8,8,"main")==0xeb4fe0 and
                    field(0xeb4fe0,8,"main")==0xeb4f38 and field(0xeb4fe8,8)==0 and
                    field(0xeb4f38,8,"main")==0xeb50f8 and field(0xeb4f40,4)==1 and
                    field(0xeb50f8,8,"main")==MAP, "different default symbol search scope")
            for offset in (0x8,0x28,0x68,0x70):
                field(MAP+offset,8,"main")
            for offset,width in ((0x32c,4),(0x330,4),(0x334,4),(0x354,1),(0x356,1)):
                field(MAP+offset,width)
            require(word(base+MAP+0x32c,4)==0,"different main bucket count")
            for addr,width in ((0xebe844,4),(0xeb4a58,1),(0xeb36d8,8),(0xeb4b20,8),
                               (0xeb4b28,8),(0xeb4b30,4)):
                field(addr,width)
            if check_rseq:
                require(word(base+0xeaaac0,8)==(1<<64)-256 and word(base+0xeaaab8,4)==28,
                        "different loader rseq offset or size")
            return words
    finally:
        os.kill(child, signal.SIGKILL)
        os.waitpid(child,0)
        os.close(fd)

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("--check-rseq", action="store_true")
    args=cli.parse_args()
    expected=json.loads(FIELDS.read_text())
    observed=observe(args.client,args.check_rseq)
    require([list(row) for row in observed]==expected,"different observed host loader fixture")
    print("fresh host main loader fields match")
