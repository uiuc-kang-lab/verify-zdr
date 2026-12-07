"""Check measured SwiGLU gate, both residual additions and final NaN masking."""
import argparse
from collections import Counter
import hashlib
from pathlib import Path
import re
import struct
import subprocess

from check_exp import check as check_exp
from check_sqrt import disassemble
from check_stack_wipe import SERVICE
from check_token import Lift
from check_wipe import block
from compare_stack_wipe import rodata


def residual(code,head):
    # One 16-lane group. Keep expressions per SIMD lane, including the
    # initialized destination words; validate all reads and stores.
    pc=head
    xmm={}
    stores={}
    reads=Counter()
    while True:
        nxt,asm=code[pc]
        op,args=asm.split(maxsplit=1)
        if op=="add":
            if args!="$0x10,%rax":
                raise ValueError("different residual stride")
            exit_pc=block(code,nxt,f"cmp $0x400,%rax\njne {head:x}")
            break
        if op=="addps":
            a,b=args.split(",")
            xmm[b]=[("add",x,y) for x,y in zip(xmm[b],xmm[a])]
        elif op=="movups":
            m=re.fullmatch(r"(0x[0-9a-f]+)\(%r14,%rax,4\),(%xmm\d+)",args)
            if m:
                offset=int(m[1],16)
                lanes=tuple(range(offset,offset+16,4))
                reads.update(lanes)
                if any(i in stores for i in lanes):
                    raise ValueError("reload after residual overwrite")
                xmm[m[2]]=lanes
            else:
                m=re.fullmatch(r"(%xmm\d+),(0x[0-9a-f]+)\(%r14,%rax,4\)",args)
                if not m:
                    raise ValueError("unexpected vector address")
                for j,expr in enumerate(xmm[m[1]]):
                    address=int(m[2],16)+4*j
                    if address in stores: raise ValueError("duplicate residual store")
                    stores[address]=expr
        else:
            raise ValueError("unexpected residual instruction")
        pc=nxt
    expected=Counter()
    for i in range(16):
        x,y=0x68+4*i,0x8068+4*i
        expected.update((x,y))
        if stores[x] not in (("add",x,y),("add",y,x)):
            raise ValueError("residual lane mismatch")
    if reads!=expected or len(stores)!=16:
        raise ValueError("different residual footprint")
    return exit_pc


def check(path,z3):
    if hashlib.sha256(path.read_bytes()).hexdigest()!=SERVICE:
        raise ValueError("wrong measured service")
    _,_,native=disassemble(path,"7decoderNtB4_7Decoder4step")
    code={pc:(end," ".join(asm.split("#")[0].split(" <")[0].split())) for pc,(end,asm) in native.items()}
    block(code,0x47c8c,"xor %eax,%eax\nxchg %ax,%ax")
    block(code,0x47fc3,"xor %eax,%eax\ndata16 cs nopw 0x0(%rax,%rax,1)")
    for head,end in ((0x47c90,0x47d08),(0x47fd0,0x48048)):
        if residual(code,head)!=end:
            raise ValueError("residual exits at a different dispatch block")
    gate_end=block(code,0x47f22,"""mov $0x241a,%r13d
lea 0x461(%rip),%rbx
nop
movss (%r14,%r13,4),%xmm0
movaps %xmm0,0x50(%rsp)
xorps 0x6928e(%rip),%xmm0
call *%rbx
addss 0x45f55c(%rip),%xmm0
movaps 0x50(%rsp),%xmm1
divss %xmm0,%xmm1
mulss 0x3000(%r14,%r13,4),%xmm1
movss %xmm1,(%r14,%r13,4)
inc %r13
cmp $0x301a,%r13
jne 47f30""")
    if gate_end!=0x47f71:
        raise ValueError("gate does not reach down projection dispatch")
    base,data=rodata(path)
    exp=check_exp(path)
    for pc,target in ((0x47f28,int(exp["symbol_address"],16)),(0x47f3b,0xb11d0),(0x47f44,0x4a74a8)):
        if f"# {target:x} " not in native[pc][1]:
            raise ValueError("different activation input or callee")
    for address,word in ((0xb11d0,0x80000000),(0x4a74a8,0x3f800000)):
        if struct.unpack_from("<I",data,address-base)[0]!=word:
            raise ValueError("different activation constant")
    block(code,0x48233,"xor %eax,%eax\ndata16 cs nopw 0x0(%rax,%rax,1)")
    block(code,0x48272,"""mov %edx,(%r14,%rax,4)
inc %rax
cmp $0x25180,%rax
jne 48240""")
    m=Lift()
    loc="(%r14,%rax,4)"
    bits=m.read(loc,32)
    m.block(native,0x48240,0x48272)
    result=m.read("%edx",32)
    expected=f"(ite (bvugt (bvand {bits} #x7fffffff) #x7f800000) #x7fc00000 {bits})"
    smt="\n".join(m.lines+[f"(assert (distinct {expected} {result}))","(check-sat)"])
    p=subprocess.run([z3,"-in"],input=smt,text=True,capture_output=True,check=True)
    if p.stdout.splitlines()!=["unsat"]:
        raise ValueError("wrong native NaN mask")
    print("3072 gate elements, two 1024-word residuals, and 151936 output words checked")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    cli.add_argument("z3",type=Path)
    args=cli.parse_args()
    check(args.service,args.z3)
