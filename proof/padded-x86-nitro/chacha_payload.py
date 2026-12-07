"""Verify Snow's seek and the measured AVX2 stream wrapper at a block boundary."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

from triton import MemoryAccess
from chacha_block import HERE, Machine, OUTPUT, STACK, STATE, equal
from decrypt_decision import step, branch, MAX_PAYLOAD
from chacha_bulk import set_reg, reg

RETURN=0x60000000
CPU=0x9b2028


def run(m,pc,stop,writes):
    for count in range(500):
        if pc==stop:
            return count
        if not any(lo<=pc<hi for lo,hi in ((0x506f0,0x507cf),(0x50a2d,0x50b11),(0x53760,0x5393b),
                    (0x53550,0x53562),(0x54c80,0x5511b),(0xa8023,0xa8055))):
            raise ValueError(f"unexpected stream path at {pc:#x}")
        pc=step(m,pc,writes)
    raise ValueError("stream wrapper exceeded instruction bound")


def seek(raw,opening):
    m=Machine(raw)
    frame=STACK-8
    start=frame+0x7c
    dest=frame+0x340
    m.setreg("rsp",frame)
    m.setreg("rbp",frame+0x450)
    m.setreg("r12",frame+0x100)
    m.setreg("r15",start)
    m.setreg("df",0)
    m.put(0x9b1ec8,8,0xa8023)
    before=[m.arbitrary(start+i) for i in range(132)]
    allowed=((frame-64,frame),(frame+0x30,frame+0x50),(start+48,start+52),(start+128,start+129),(dest,dest+132))
    count=run(m,0x506f0 if opening else 0x50a2d,0x53980 if opening else 0x54370,allowed)
    expected=before.copy()
    expected[48:52]=[m.a.bv(x,8) for x in (1,0,0,0)]
    expected[128]=m.a.bv(0,8)
    m.equal(dest,expected,"payload state after seek")
    if m.get("rdi" if opening else "rsi")+0x240!=dest:
        raise ValueError("wrong detached stream state placement")
    return count


def capacity_guard(raw):
    m=Machine(raw)
    a=m.a
    length=a.zx(1,a.variable(m.cpu.newSymbolicVariable(63)))
    counter=a.variable(m.cpu.symbolizeMemory(MemoryAccess(STATE+48,4)))
    m.setreg("rsp",STACK)
    m.setreg("rdi",STATE)
    set_reg(m,"rdx",length)
    m.put(STATE+128,1,0)
    writes=((STACK-112,STACK),)
    run(m,0x54c80,0x54cf9,writes)
    room=a.zx(32,~counter)*64
    branch(m,0x54cf9,a.bvule(length,room),0x54e06,0x54cff,writes,"stream capacity guard")
    return 64*((1<<32)-2)


def wrapper(raw,tail,counter=1):
    m=Machine(raw)
    a=m.a
    # The rebased pointer places the first byte after all complete blocks at
    # OUTPUT. The block theorem covers the separate, preceding full prefix.
    limit=(min(MAX_PAYLOAD,64*((1<<32)-1-counter))-tail)//64
    candidate=a.variable(m.cpu.newSymbolicVariable(32))
    q=a.zx(32,a.ite(a.bvule(candidate,a.bv(limit,32)),candidate,a.bv(0,32)))
    size=q*64+tail
    base=a.bv(OUTPUT,64)-q*64
    m.setreg("rsp",STACK)
    m.put(STACK,8,RETURN)
    m.setreg("rdi",STATE)
    set_reg(m,"rsi",base)
    set_reg(m,"rdx",size)
    m.put(CPU,1,1)
    state=[a.variable(m.cpu.symbolizeMemory(MemoryAccess(STATE+4*i,4))) for i in range(16)]
    state[12]=a.bv(counter,32)
    m.put(STATE+48,4,counter)
    m.put(STATE+128,1,0)
    old_cache=[m.arbitrary(STATE+64+i) for i in range(64)]
    source=[m.arbitrary(OUTPUT+i) for i in range(tail)]
    saved=[getattr(m.r,r) for r in ("rbx","rbp","r12","r13","r14","r15")]
    incoming=[a.variable(m.cpu.symbolizeRegister(r)) for r in saved]
    stack=((STACK-112,STACK),)
    count=run(m,0x54c80,0x52da0,stack)
    desc=m.get("rsi")
    if m.get("rdi")!=STATE:
        raise ValueError("wrong bulk state")
    equal(m,[m.mem(desc+i,8) for i in (0,8,16)],[base,base,q],"payload descriptor")
    next_counter=a.extract(31,0,q)+counter
    m.cpu.assignSymbolicExpressionToMemory(m.cpu.newSymbolicExpression(next_counter),MemoryAccess(STATE+48,4))
    pc=m.ret()
    stream=old_cache
    if tail:
        count+=run(m,pc,0x52c40,stack)
        if (m.get("rdi"),m.get("rsi"))!=(STATE,STATE+64):
            raise ValueError("wrong last-block buffers")
        stream=[m.arbitrary(STATE+64+i) for i in range(64)]
        next_counter+=1
        m.cpu.assignSymbolicExpressionToMemory(m.cpu.newSymbolicExpression(next_counter),MemoryAccess(STATE+48,4))
        pc=m.ret()
    count+=run(m,pc,RETURN,stack+((OUTPUT,OUTPUT+tail),(STATE+128,STATE+129)))
    if tail:
        m.equal(OUTPUT,[x^y for x,y in zip(source,stream)],"partial payload XOR")
    m.equal(STATE+64,stream,"retained stream cache")
    state[12]=next_counter
    equal(m,[m.mem(STATE+4*i,4) for i in range(16)]+[m.mem(STATE+128)],state+[a.bv(tail,8)],"payload final state")
    equal(m,[m.cpu.getRegisterAst(r) for r in saved],incoming,"stream wrapper ABI")
    if m.get("rsp")!=STACK+8:
        raise ValueError("incorrect wrapper return")
    return count


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    path=parser.parse_args().service
    raw=path.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    if digest!=json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    relocs=subprocess.check_output(["readelf","-rW",path],text=True)
    if not re.search(r"^0*9b1ec8\s+\w+\s+R_X86_64_RELATIVE\s+a8023$",relocs,re.M):
        raise ValueError("unexpected memcpy relocation")
    result=dict(service_sha256=digest, seek_instructions=[seek(raw,o) for o in (False,True)],
                block_zero_wrapper=wrapper(raw,32,0),detached_maximum=MAX_PAYLOAD,stream_maximum_from_counter_one=capacity_guard(raw),
                payload_fragments=[wrapper(raw,i) for i in range(64)])
    altered=bytearray(raw)
    if altered[0x50ace]!=64:
        raise ValueError("wrong seek mutation site")
    altered[0x50ace]=0
    try:
        seek(bytes(altered),False)
    except ValueError as exc:
        if not str(exc).startswith("payload state after seek"):
            raise
    else:
        raise ValueError("accepted wrong payload counter")
    result["rejected_mutation"]="0x50ace"
    result["inputs_sha256"]={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in
        ("chacha_payload.py","chacha_bulk.py","chacha_block.py","decrypt_decision.py","entropy.py")}
    print(json.dumps(result,indent=2))
