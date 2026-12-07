"""Check the signed AVX2 cached-point lookup used by the Edwards window loop."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

from triton import Instruction
from chacha_block import HERE, OUTPUT, STACK, equal, vector, words
from decrypt_decision import RETURN, step
from noise_split import KEY, start
from sha256_digest import word
from snow_sha256 import returned
from x25519_affine import PRIME
from x25519_public import COPY, SELECT, avx_run

NEG = 0x5d5c0
SLOTS = {0x9b1a28:0x58050,0x9b1d50:NEG,0x9b1ec8:COPY}


def lookup(raw):
    m,saved=start(raw)
    a=m.a
    m.setreg("rsi",KEY)
    digit=a.variable(m.cpu.symbolizeRegister(m.r.rdx))
    digit=a.extract(7,0,digit)
    for slot,target in SLOTS.items():
        m.put(slot,8,target)
    m.cpu.setConcreteMemoryAreaValue(0x9905e0,raw[0x9905e0:0x990680])
    identity=[int.from_bytes(raw[addr:addr+32],"little") for addr in range(0x9905e0,0x990680,32)]
    def limb(block,i):
        return (block>>(32*i)) & 0xffffffff
    coords=[sum((limb(v,i)+(limb(v,i+2)<<26))<<(51*j) for j,v in enumerate(identity))%PRIME for i in (0,1,4,5)]
    if coords!=[121666,121666,243332,0]:
        raise ValueError("cached identity")
    selected=[a.bv(n,256) for n in identity]
    magnitude=a.ite(a.bvslt(digit,a.bv(0,8)),-digit,digit)
    for row in range(8):
        for j in range(5):
            v=word(m,KEY+row*160+32*j,32)
            selected[j]=a.ite(magnitude==a.bv(row+1,8),v,selected[j])
    writes=((STACK-0x200,STACK),(OUTPUT,OUTPUT+160))
    regions=((SELECT,0x5a64e),(0x5af10,0x5af51),(0x58050,0x5805b),(0x5c8d0,0x5c947),(COPY,0xa8055))
    avx_run(m,SELECT,NEG,regions,writes)
    source,dest=m.get("rsi"),m.get("rdi")
    equal(m,[m.mem(source+32*j,32) for j in range(5)],selected,"cached point magnitude")
    negated=[word(m,dest+32*j,32) for j in range(5)]
    avx_run(m,m.ret(),RETURN,regions,writes)
    expect=[a.ite(a.bvslt(digit,a.bv(0,8)),n,p) for n,p in zip(negated,selected)]
    equal(m,[m.mem(OUTPUT+32*j,32) for j in range(5)],expect,"cached point sign")
    if m.get("rax")!=OUTPUT:
        raise ValueError("cached point output pointer")
    returned(m,saved)


def negate(raw):
    m,saved=start(raw)
    a=m.a
    m.setreg("rsi",KEY)
    for lo,hi in ((0x990260,0x9902a0),(0xb5500,0xb5510)):
        m.cpu.setConcreteMemoryAreaValue(lo,raw[lo:hi])
    expected=[]
    bias=0
    for j in range(5):
        v=[word(m,KEY+32*j+4*i,4) for i in range(8)]
        low=2*((1<<26)-(19 if j==0 else 1))
        high=2*((1<<25)-1)
        bias+=(low+(high<<26))<<(51*j)
        expected.extend([v[1],v[0],v[3],v[2],v[4],low-v[5],v[6],high-v[7]])
    if bias!=2*PRIME:
        raise ValueError("cached point negation bias")
    pc=NEG
    writes=((OUTPUT,OUTPUT+160),)
    while pc!=0x5d65d:
        if not NEG<=pc<0x5d65d:
            raise ValueError("unexpected negation control")
        ins=Instruction(pc,raw[pc:pc+15])
        m.cpu.disassembly(ins)
        op=ins.getDisassembly().split()[0]
        if op in ("vbroadcasti128","vpermd","vpblendd"):
            dest,*args=ins.getOperands()
            if dest.getSize()!=32:
                raise ValueError("unexpected negation vector width")
            if op=="vbroadcasti128":
                [src]=args
                if src.getSize()!=16 or src.getBaseRegister().getName()!="rip" or src.getIndexRegister().getName()!="unknown":
                    raise ValueError("unexpected negation broadcast")
                address=(pc+ins.getSize()+src.getDisplacement().getValue())%(1<<64)
                result=[m.mem(address+4*i,4) for i in range(4)]*2
            elif op=="vpermd":
                indices,data=(words(m,x.getName()) for x in args)
                result=[data[m.fixed(v)&7] for v in indices]
            else:
                left,right,mask=args
                lhs,rhs=words(m,left.getName()),words(m,right.getName())
                result=[rhs[i] if (mask.getValue()>>i)&1 else lhs[i] for i in range(8)]
            vector(m,dest.getName(),result)
            pc+=ins.getSize()
        else:
            pc=step(m,pc,writes)
    avx_run(m,pc,RETURN,((NEG,0x5d661),),writes)
    equal(m,[m.mem(OUTPUT+4*i,4) for i in range(40)],expected,"cached point negation")
    if m.get("rax")!=OUTPUT:
        raise ValueError("negated point return pointer")
    returned(m,saved)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    service=parser.parse_args().service
    raw=service.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    if digest!=json.loads((HERE/"x25519-differential-evidence.json").read_bytes())["service_sha256"]:
        raise ValueError("different measured service")
    relocs=subprocess.check_output(["readelf","-rW",service],text=True)
    for slot,target in SLOTS.items():
        if not re.search(rf"^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}$",relocs,re.M):
            raise ValueError("different lookup relocation")
    lookup(raw)
    negate(raw)
    rejected=[]
    for addr,fn,label in ((0x5a4f0,lookup,"cached point magnitude"),(0x990260+20,negate,"cached point negation")):
        changed=bytearray(raw)
        changed[addr]^=1
        try:
            fn(bytes(changed))
        except ValueError as exc:
            if not str(exc).startswith(label):
                raise
        else:
            raise ValueError("accepted altered lookup")
        rejected.append(hex(addr))
    sources=("x25519_lookup.py","x25519_public.py","x25519-differential-evidence.json","chacha_block.py",
             "chacha_bulk.py","entropy.py","noise_split.py","decrypt_decision.py","sha256_digest.py","snow_sha256.py")
    print(json.dumps(dict(service_sha256=digest,entries=8,rejected_mutations=rejected,inputs_sha256={
        s:hashlib.sha256((HERE/s).read_bytes()).hexdigest() for s in sources}),indent=2))
