"""Observe the initial guest mappings for the unmodified, pinned static process."""
import os
from pathlib import Path
import re
import subprocess

from images import require, sha

QEMU = "73cc2584f119f9e74c85c0a8549dbb6fd104ae3897a06a7500797f9e5b4d0943"


def inspect(layout, start_sp):
    ranges = [(int(a,16),int(b,16),bits) for a,b,bits in
              re.findall(r"^([0-9a-f]{16})-([0-9a-f]{16}) [0-9a-f]{16} ([r-][w-][x-])$",layout,re.M)]
    require(ranges and all(a<b for a,b,_ in ranges) and
            all(a[1]<=b[0] for a,b in zip(ranges,ranges[1:])),"non-disjoint guest VMAs")
    def covering(addr,size):
        found=[r for r in ranges if r[0]<=addr and addr+size<=r[1]]
        require(len(found)==1,"missing VMA for guest range")
        return found[0]
    stack=covering(start_sp,1)
    ro=covering(0x200000,9393792)
    rw=covering(0xbabc38,21448)
    require(stack!=rw and stack!=ro and stack[2]=="rw-","entry SP outside distinct writable stack segment")
    require(ro[2]=="r--" and rw[2]=="rw-","unexpected metadata segment permissions")
    return {"initial_stack_vma_bytes":stack[1]-stack[0],"initial_sp_inside":True,
            "file_vmas":[[hex(r[0]),hex(r[1]),r[2]] for r in (ro,rw)],
            "disjoint_from_entry_stack":True}


def run(qemu, image, work):
    require(sha(qemu.read_bytes())==QEMU,"unexpected QEMU binary")
    log=work/"initial-pages.log"
    guest=subprocess.run([qemu,"-d","page","-D",log,"-0","nitro-service",image],
                         env={"PATH":os.environ.get("PATH","")},stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE,timeout=15)
    require(guest.returncode==1,"unexpected unprovisioned startup result")
    source=log.read_text()
    require(source.count("page layout changed following binary load")==1,"ambiguous loader entry")
    data=source.split("page layout changed following binary load",1)[1]
    layout,rest=data.split("start_code",1)
    sp=int(re.search(r"^start_stack 0x([0-9a-f]+)$",rest,re.M)[1],16)
    require(int(re.search(r"^entry\s+0x([0-9a-f]+)$",rest,re.M)[1],16)==0xb05680,"wrong entry")
    report=inspect(layout,sp)
    try:
        inspect(layout,0xbabd00)
    except ValueError as problem:
        require("distinct writable stack" in str(problem),"wrong placement control")
    else:
        raise ValueError("accepted a stack alias in the real RW image mapping")
    return report
