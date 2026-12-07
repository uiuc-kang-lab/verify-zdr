"""Check the native append's final stack overwrite on every ordinary return."""
import argparse
from collections import deque
import hashlib
from pathlib import Path
import re

from check_sqrt import disassemble, output
from check_wipe import block

SERVICE = "6bf558233a25fdb02a71c3b1fb4c06ec964be17167fc7bf7aab2e0d496b528f4"
MEMSET = "96fad879863677814cd5bb62b81ff2e62e97474eb640d33d3aa4e0783b5377bb"


def memset_body(path,entry):
    if not re.search(rf"^0*{entry:x} T memset$",output("nm","-n",path),re.M):
        raise ValueError("unexpected memset entry")
    size=196
    asm=output("objdump","-dw",f"--start-address={entry:#x}",f"--stop-address={entry+size:#x}",path)
    raw=b"".join(bytes.fromhex(line.split("\t")[1]) for line in asm.splitlines() if len(line.split("\t"))==3)
    if len(raw)!=size:
        raise ValueError("incomplete memset body")
    return raw


def check(path):
    if hashlib.sha256(path.read_bytes()).hexdigest()!=SERVICE:
        raise ValueError("different service")
    start,end,body=disassemble(path,"13decoder_cache9append_kv",kind_expected="t")
    code={pc:(nxt," ".join(asm.split("#")[0].split(" <")[0].split())) for pc,(nxt,asm) in body.items()}
    block(code,0x49170,"""lea 0x18(%rsp),%rdi
xor %ebx,%ebx
mov $0x2000,%edx
xor %esi,%esi
call *0x58034c(%rip)""")
    wipe=0x4933b
    block(code,wipe,"""mov $0x2000,%edx
lea 0x18(%rsp),%rbx
mov %rbx,%rdi
xor %esi,%esi
call *0x580180(%rip)
mov %rbx,0x10(%rsp)
lea 0x10(%rsp),%rax
mov %ebp,%eax
add $0x2018,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")
    # Explore all branch outcomes. Only the first instruction of the wipe
    # epilogue is an admissible incoming edge from the body.
    pending=deque([start]); seen=set()
    while pending:
        pc=pending.popleft()
        if pc in seen: continue
        seen.add(pc)
        nxt,asm=code[pc]
        op=asm.split()[0]
        if op=="ret":
            if pc!=0x4936d: raise ValueError("unwiped return")
            continue
        if op=="call":
            if pc in (0x49310,0x4937b,0x4938e) and "# 5c9648 " in body[pc][1]:
                continue  # nonreturning bounds panic
            if pc not in (0x4917e,0x4934a) or "# 5c94d0 " not in body[pc][1]:
                raise ValueError("unknown call")
        successors=[] if op=="jmp" else [nxt]
        if op.startswith("j"): successors.append(int(asm.split()[1],16))
        for dest in successors:
            if wipe<dest<=0x4936d and not (wipe<=pc<dest and dest==nxt):
                raise ValueError("can enter inside wipe epilogue")
            pending.append(dest)
    if 0x4936d not in seen:
        raise ValueError("return was not reached")
    if not re.search(r"^0*5c94d0\s+\S+\s+R_X86_64_RELATIVE\s+a3e3a$",output("readelf","-Wr",path),re.M):
        raise ValueError("different memset relocation")
    if hashlib.sha256(memset_body(path,0xa3e3a)).hexdigest()!=MEMSET:
        raise ValueError("different implementation of the checked memset")
    print("every ordinary cache append return passes the 8192-byte final zero-fill")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    check(cli.parse_args().service)
