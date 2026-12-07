"""Check x86 attention control and addresses to return or a public error call."""
import argparse
from collections import deque
import hashlib
from pathlib import Path
import re

from check_embedding import SERVICE
from check_exp import check as check_exp
from check_rounds import FAMILIES, REG, width
from check_sqrt import check as check_sqrt, disassemble, output

ENTRY = 0x493a1
STACK = re.compile(r"(0x[0-9a-f]+)?\(%rsp\)")
DESCRIPTOR = {0x493c1,0x493cd,0x493d1,0x493d5,0x493f1,0x493f5,0x493f9}
VOLATILE = ("rax","rcx","rdx","rsi","rdi","r8","r9","r10","r11")
BRANCH = {"ja","jae","jb","je","jne","jo","jmp"}


def register_bytes(r, write=False):
    n = width(r)
    return {(FAMILIES[r[1:]],i) for i in range(8 if write and n==4 else n)}


def transfer(code, pc, s, bias, panic_slots, *, descriptor_sites=DESCRIPTOR, check_call=None):
    site=pc-bias
    nxt,asm = code[pc]
    op,*rest=asm.split(maxsplit=1)
    args=rest[0].split("#")[0].strip() if rest else ""
    p=re.split(r",(?![^()]*\))",args)
    def address(x):
        for r in REG.findall(x):
            if r!="rip" and register_bytes("%"+r)&s:
                raise ValueError(f"private address at {pc:x}")
    def location(x,size,write=False):
        if x.startswith("%xmm"):
            return {"simd"}  # always private
        if REG.fullmatch(x):
            return register_bytes(x,write)
        if x.startswith("$"):
            return set()
        address(x)
        m=STACK.fullmatch(x)
        if m:
            a=int(m[1] or "0",16)
            return set(range(a,a+size))
        if site in descriptor_sites and x.endswith("(%rdi)"):
            return set()
        if "(%rip)" in x:
            return set()
        return {"tensor"}  # input/cache/work/output contents arbitrary
    def access(x,size):
        return bool(location(x,size)&s)
    def store(x,size,private):
        loc=location(x,size,True)
        if loc & {"tensor","simd"}:
            return
        if private:
            s.update(loc)
        else:
            s.difference_update(loc)
    if op in BRANCH:
        if op!="jmp" and "flags" in s:
            raise ValueError(f"private branch at {pc:x}")
        target=int(p[0].split()[0],16)
        return [target] if op=="jmp" else [target,nxt]
    if site==0x49d11:
        return []  # common stack restoration and return
    if op=="call":
        if check_call is not None:
            check_call(pc,s)
        elif site==0x494bc:
            address(args)
        elif site==0x49713:
            if any(register_bytes("%"+r)&s for r in ("rdi","rsi","rdx")):
                raise ValueError("private memset arguments")
        elif site not in (0x49686,0x49bc7,0x49bec):
            if not any(f"# {slot:x} <" in asm for slot in panic_slots):
                raise ValueError("unexpected call")
            return []  # bounds panic entry
        for r in VOLATILE:
            s.update(register_bytes("%"+r))
        s.add("flags")
        return [nxt]
    if op=="nopl":
        return [nxt]
    if op in ("movss","movups","movaps","mulps","mulss","addss","addps",
              "divss","divps","subss","shufps","xorps","pxor","movd","ucomiss"):
        n=16 if op in ("movups","movaps") else 4
        for x in p:
            access(x,n)
        if op=="ucomiss":
            s.add("flags")
        elif op.startswith("mov"):
            store(p[-1],n,True)
        elif not p[-1].startswith("%xmm"):
            raise ValueError("unclassified SIMD result")
        return [nxt]
    n=next((width(x) for x in p if REG.fullmatch(x)),1 if op=="testb" else 8)
    if op=="lea":
        # Conservatively require even arithmetic LEAs to have common inputs.
        address(p[0])
        store(p[1],8,False)
    elif op == "movzbl":
        store(p[1],4,access(p[0],1))
    elif op in ("mov","movq","movabs"):
        store(p[1],n,access(p[0],n))
    elif op in ("seta","setb"):
        store(p[0],1,"flags" in s)
    elif op in ("mul","mulq"):
        private = access(p[0],8) or access("%rax",8)
        for r in ("%rax","%rdx"):
            store(r,8,private)
        if private: s.add("flags")
        else: s.discard("flags")
    elif op in ("add","addq","and","cmp","cmpq","imul","inc","neg","or","shl","shr","sub","test","testb","xor"):
        private=any([access(x,n) for x in p])
        if op=="xor" and p[0]==p[1]: private=False
        if private or (op=="inc" and "flags" in s): s.add("flags")
        else: s.discard("flags")
        if op not in ("cmp","cmpq","test","testb"):
            store(p[-1],n,private)
    else:
        raise ValueError("unknown instruction "+asm)
    return [nxt]


def flow(code, extra=(), *, bias=0, panic_slots=(0x5c95b8,0x5c9648)):
    s={"simd","tensor","flags",*extra}
    s.update(range(0xc8))
    for r in ("rax","rbp","rbx","r10","r11","r12","r13","r14","r15"):
        s.update(register_bytes("%"+r))
    states={ENTRY+bias:s}
    queue=deque([ENTRY+bias])
    while queue:
        pc=queue.popleft()
        s=states[pc].copy()
        for dest in transfer(code,pc,s,bias,panic_slots):
            if dest not in states or not s<=states[dest]:
                states[dest]=states.get(dest,set())|s
                queue.append(dest)
    return len(states)


def check(path):
    if hashlib.sha256(path.read_bytes()).hexdigest()!=SERVICE:
        raise ValueError("wrong measured service")
    relocs=output("readelf","-Wr",path)
    for slot,target in (("5c9338","49db0"),("5c9b30","48390"),("5c94d0","a3e2a")):
        if not re.search(rf"^0*{slot}\s+\S+\s+R_X86_64_RELATIVE\s+{target}$",relocs,re.M):
            raise ValueError("different helper relocation")
    _,_,code=disassemble(path,"17decoder_attention3run")
    check_sqrt(path)
    check_exp(path)
    for pc,target in ((0x4947f,"49db0"),(0x49ba4,"49db0"),(0x49686,"5c9b30"),
                      (0x49713,"5c94d0"),(0x49bc7,"5c9338"),(0x49bec,"5c9338")):
        if not re.search(rf"# {target} <",code[pc][1]):
            raise ValueError("different native helper reference")
    checked=flow(code)
    for changed in (register_bytes("%rdi"), {0x108}):
        try:
            flow(code,changed)
        except ValueError as error:
            if "private address" not in str(error) and "private memset" not in str(error):
                raise
        else:
            raise ValueError("private pointer control survived")
    return checked


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    print(check(cli.parse_args().service),"attention instruction sites checked")
