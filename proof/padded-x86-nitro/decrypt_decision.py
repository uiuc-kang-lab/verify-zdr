"""Verify the measured x86 detached tag decision and Snow's result encoding."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

from triton import EXCEPTION, Instruction, MemoryAccess
from chacha_block import HERE, Machine, OUTPUT, STACK, STATE, equal

WIRE_TAG = OUTPUT+0x1000
RESULT = OUTPUT+0x2000
RETURN = 0x60000000
MAX_PAYLOAD = (1<<38)-65
SLOT = 0x9b1a28
HELPER = 0x58050


def step(m,pc,stores,branch=False):
    m.setreg("rip",pc)
    ins=Instruction(pc,m.raw[pc:pc+15])
    if m.cpu.processing(ins)!=EXCEPTION.NO_FAULT:
        raise ValueError(f"unsupported {ins}")
    for cell,_ in ins.getLoadAccess()+ins.getStoreAccess():
        lea=cell.getLeaAst()
        if lea is not None:
            m.fixed(lea)
    for cell,_ in ins.getStoreAccess():
        addr=cell.getAddress()
        if not any(lo<=addr<=hi-cell.getSize() for lo,hi in stores):
            raise ValueError(f"unexpected write at {pc:#x}")
    return m.cpu.getRegisterAst(m.r.rip) if branch else m.get("rip")


def run(m,pc,stop,regions,stores):
    for count in range(1500):
        if pc==stop:
            return count
        if not any(lo<=pc<hi for lo,hi in regions):
            raise ValueError(f"unexpected control at {pc:#x}")
        pc=step(m,pc,stores)
    raise ValueError("instruction bound exceeded")


def branch(m,pc,cond,yes,no,stores,label):
    actual=step(m,pc,stores,branch=True)
    equal(m,[actual],[m.a.ite(cond,m.a.bv(yes,64),m.a.bv(no,64))],label)


def wire_operands(raw):
    m=Machine(raw)
    a=m.a
    m.put(0x9b1ec8,8,0xa8023)
    m.put(0x9b15b0,8,0x56ee0)
    m.setreg("rsp",STACK)
    m.setreg("rdi",RESULT)
    m.setreg("rsi",STATE)
    m.put(STACK+16,8,OUTPUT)
    def variable(reg):
        return a.variable(m.cpu.symbolizeRegister(getattr(m.r,reg)))
    wire=variable("r9")
    aad=variable("rcx")
    aad_size=variable("r8")
    size=a.variable(m.cpu.symbolizeMemory(MemoryAccess(STACK+8,8)))
    capacity=a.variable(m.cpu.symbolizeMemory(MemoryAccess(STACK+24,8)))
    regions=((0x50620,0x507cf),)
    stack=((STACK-1280,STACK),)
    run(m,0x50620,0x50646,regions,stack)
    branch(m,0x50646,a.bvult(size,a.bv(16,64)),0x50943,0x5064c,stack,"tag extent guard")
    run(m,0x5064c,0x50653,regions,stack)
    branch(m,0x50653,a.bvugt(size-16,capacity),0x50955,0x50659,stack,"output capacity guard")
    run(m,0x50659,0xa8023,regions,stack)
    equal(m,[m.cpu.getRegisterAst(m.r.rsi),m.cpu.getRegisterAst(m.r.rdx)],
          [wire,size-16],"Snow ciphertext copy operands")
    if m.get("rdi")!=OUTPUT:
        raise ValueError("wrong Snow copy destination")
    pc=m.ret()
    frame=m.get("rsp")
    # Contract calls may replace every output byte and caller-saved register.
    # The input wire and output slice are valid, separately allocated regions.
    for target,destinations in (
            (0x528d0,(("rdi",0x7c,0x84),)),
            (0x54c80,(("rdi",0x7c,0x84),("rsi",0x30,0x20))),
            (0x56ee0,(("rdi",0x100,0x240),)),
            (0x53760,(("rdi",0x7c,0x84),)),
            (0xa8023,(("rdi",0x340,0x84),))):
        run(m,pc,target,regions,stack)
        for reg,offset,extent in destinations:
            if m.get(reg)!=frame+offset:
                raise ValueError("unexpected key setup destination")
            for i in range(extent):
                m.arbitrary(frame+offset+i)
        pc=m.ret()
    run(m,pc,0x53980,regions,stack)
    equal(m,[m.cpu.getRegisterAst(getattr(m.r,r)) for r in ("rsi","rdx","r8","r9")],
          [aad,aad_size,size-16,wire+size-16],"Snow detached arguments")
    if m.get("rdi")!=frame+0x100 or m.get("rcx")!=OUTPUT:
        raise ValueError("incorrect detached state or ciphertext destination")
    return True


def check(raw,match=True,oversized=False):
    m=Machine(raw)
    a=m.a
    m.put(SLOT,8,HELPER)
    m.put(0x9b1908,8,0x56e90)
    # Execute the Snow call site, the detached frame setup, and both returns.
    outer=STACK+0x438
    inner_rbp=outer-16
    inner=((inner_rbp-40)&~31)-0x2a0
    caller_rbp=outer+0x430
    scratch=((inner-32,outer),(outer+0x10,outer+0x30))
    state=outer+0x100
    state_stores=((state,state+0x2c1),)
    for i in range(0x2c1):
        m.arbitrary(state+i)
    m.setreg("rsp",outer)
    m.setreg("rbp",caller_rbp)
    m.put(caller_rbp+8,8,RETURN)
    m.put(caller_rbp+0x18,8,OUTPUT)
    m.put(outer+0x58,8,RESULT)
    m.setreg("r12",state)
    m.setreg("r13",WIRE_TAG)
    length=a.variable(m.cpu.symbolizeRegister(m.r.r14))
    untouched=m.a.variable(m.cpu.symbolizeMemory(MemoryAccess(RESULT+8,8)))
    count=run(m,0x507b3,0x539b1,((0x507b3,0x507cf),(0x53980,0x539b1)),scratch)
    branch(m,0x539b1,a.bvule(length,a.bv(MAX_PAYLOAD,64)),0x53c2e,0x539b7,scratch,"payload size guard")
    if oversized:
        count+=run(m,0x539b7,0x507cf,((0x539b7,0x53c2e),(0x56e90,0x56eca),(0x5435d,0x5436c)),
                   scratch+state_stores)
    else:
        count+=run(m,0x53c2e,0x53c69,((0x53c2e,0x53c69),),scratch)
        if m.get("rsp")!=inner or m.fixed(m.mem(inner+0x38,8))!=WIRE_TAG or m.fixed(m.mem(inner+0x20,8))!=OUTPUT:
            raise ValueError("incorrect saved authentication operands")
        equal(m,[m.mem(inner+0x28,8)],[length],"saved payload length")
        # The authentication loops supply the computed tag at this frame slot.
        computed=a.variable(m.cpu.symbolizeMemory(MemoryAccess(inner,16)))
        supplied=a.variable(m.cpu.symbolizeMemory(MemoryAccess(WIRE_TAG,16)))
        count+=run(m,0x53f11,0x540d8,((0x53f11,0x540d8),(HELPER,HELPER+11)),scratch)
        agreement=computed==supplied
        failure=a.ite(agreement,a.bv(0,8),a.bv(1,8))
        equal(m,[m.cpu.getRegisterAst(m.r.al)],[failure],"detached status")
        branch(m,0x540d8,agreement,0x540da,0x540f6,scratch,"tag equality branch")
        # Specialize the proved status on each successor.
        m.setreg("al",int(not match))
        pc=0x540f6
        if match:
            count+=run(m,0x540da,0x54c80,((0x540da,0x540f3),),scratch)
            if (m.get("rdi"),m.get("rsi"))!=(state+0x240,OUTPUT):
                raise ValueError("incorrect decryption buffers")
            equal(m,[m.cpu.getRegisterAst(m.r.rdx)],[length],"decryption length")
            # Returning payload cipher under the SysV ABI. Its bytes have
            # a separate proof obligation; the status must survive the call.
            pc=m.ret()
        count+=run(m,pc,0x507cf,((0x540f3,0x5436c),),scratch+((state+0x240,state+0x2c1),))
    wipe_start=0 if oversized else 0x240
    m.equal(state+wipe_start,[a.bv(0,8)]*(0x2c1-wipe_start),"state cleanup at detached return")
    bad=oversized or not match
    equal(m,[m.cpu.getRegisterAst(m.r.al)],[a.bv(int(bad),8)],"detached return")
    count+=run(m,0x507cf,RETURN,((0x507cf,0x50943),),scratch+((RESULT,RESULT+16),))
    expected=[a.bv(int(bad),8),untouched if bad else length]
    equal(m,[m.mem(RESULT),m.mem(RESULT+8,8)],expected,"Snow result")
    if bad:
        equal(m,[m.mem(RESULT+1)],[a.bv(6,8)],"Snow decrypt error")
    if m.get("rax")!=RESULT or m.get("rsp")!=caller_rbp+16:
        raise ValueError("incorrect Snow return")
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
    for slot,target in ((SLOT,HELPER),(0x9b1908,0x56e90),(0x9b1ec8,0xa8023),(0x9b15b0,0x56ee0)):
        if not re.search(rf"^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}$",relocs,re.M):
            raise ValueError("incorrect helper relocation")
    result=dict(service_sha256=digest,maximum_payload=MAX_PAYLOAD,
                wire_arguments=wire_operands(raw),match=check(raw),mismatch=check(raw,False),oversized=check(raw,oversized=True))
    rejected=[]
    for addr,old,new,reason in ((0x540b6,15,14,"detached status"),
                                (0x540d8,0x74,0x75,"tag equality branch"),
                                (0x507df,6,5,"Snow decrypt error")):
        changed=bytearray(raw)
        if changed[addr]!=old:
            raise ValueError("unexpected mutation site")
        changed[addr]=new
        try:
            check(bytes(changed),False)
        except ValueError as exc:
            if not str(exc).startswith(reason):
                raise
        else:
            raise ValueError("accepted changed authentication decision")
        rejected.append(hex(addr))
    result["rejected_mutations"]=rejected
    result["inputs_sha256"]={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest()
                             for f in ("decrypt_decision.py","chacha_block.py","entropy.py")}
    print(json.dumps(result,indent=2))
