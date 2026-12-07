"""Check the measured Snow seal adapter under the linked AEAD and memcpy contracts."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

from triton import EXCEPTION, Instruction, MemoryAccess
from chacha_block import HERE, Machine, STACK, STATE, equal
from decrypt_decision import MAX_PAYLOAD, RETURN, branch, run

SLOTS = {0x9b1ec8:0xa8023, 0x9b15b0:0x56ee0}
SNOW = ((0x50970,0x50bf2),)
DETACHED = ((0x54370,0x543a7),(0x54676,0x54680),(0x54987,0x54c55))


def check(raw):
    m = Machine(raw)
    a = m.a
    for slot, target in SLOTS.items():
        m.put(slot,8,target)
    m.setreg("rsp",STACK)
    m.setreg("rdi",STATE)
    m.put(STACK,8,RETURN)
    def register(name):
        return m.cpu.getRegisterAst(getattr(m.r,name))
    def variable(name):
        return a.variable(m.cpu.symbolizeRegister(getattr(m.r,name)))
    def memory(addr,size):
        return a.variable(m.cpu.symbolizeMemory(MemoryAccess(addr,size)))
    preserved = {name:variable(name) for name in ("rbx","rbp","r12","r13","r14","r15")}
    aad, aad_size, plain, size = [variable(r) for r in ("rdx","rcx","r8","r9")]
    dest, capacity = memory(STACK+8,8), memory(STACK+16,8)
    # Give the symbolic destination a representative address away from the stack.
    m.cpu.setConcreteVariableValue(dest.getSymbolicVariable(),0x52000000)
    stack = ((STACK-0x800,STACK),)
    run(m,0x50970,0x50998,SNOW,stack)
    branch(m,0x50998,a.bvult(capacity,size),0x50bf2,0x5099e,stack,"plaintext capacity")
    run(m,0x5099e,0xa8023,SNOW,stack)
    equal(m,[register(r) for r in ("rdi","rsi","rdx")],[dest,plain,size],"plaintext copy")
    pc = m.ret()
    frame = m.get("rsp")
    for target, writes in ((0x528d0,(("rdi",0x7c,132),)), (0x54c80,(("rdi",0x7c,132),("rsi",0x30,32))),
                           (0x56ee0,(("rdi",0x100,0x240),)), (0x53760,(("rdi",0x7c,132),)),
                           (0xa8023,(("rdi",0x340,132),))):
        run(m,pc,target,SNOW,stack)
        for reg,offset,extent in writes:
            if m.get(reg)!=frame+offset:
                raise ValueError("unexpected setup write destination")
            for i in range(extent):
                m.arbitrary(frame+offset+i)
        pc = m.ret()
    run(m,pc,0x54370,SNOW,stack)
    result, state = frame+0x7c, frame+0x100
    equal(m,[register(r) for r in ("rdi","rsi","rdx","rcx","r8","r9")],
          [a.bv(result,64),a.bv(state,64),aad,aad_size,dest,size],"detached seal operands")
    run(m,0x54370,0x543a1,DETACHED,stack)
    branch(m,0x543a1,a.bvule(size,a.bv(MAX_PAYLOAD,64)),0x54676,0x543a7,stack,"detached limit")
    run(m,0x54676,0x54680,DETACHED,stack)
    # The checked Poly1305 handoff restores r15 from this slot before writing the tag.
    saved_result = m.fixed(m.mem(m.get("rsp")+0x38,8))
    if saved_result != result or m.get("r14") != state:
        raise ValueError("wrong detached frame")
    m.setreg("r15",saved_result)
    tag = memory(result+1,16)
    m.arbitrary(result)
    run(m,0x54987,0x50b11,DETACHED,((result,result+1),(state+0x240,state+0x2c1)))
    equal(m,[m.mem(result),m.mem(result+1,16)],[a.bv(0,8),tag],"detached success and tag")
    run(m,0x50b11,0x50bcd,SNOW,((frame+16,frame+48),(state,state+16)))
    branch(m,0x50bcd,a.bvule(capacity-size,a.bv(15,64)),0x50c29,0x50bcf,stack,"tag capacity")
    run(m,0x50bcf,0x50bd7,SNOW,())
    # Triton concretizes symbolic memory addresses. Check the address expression
    # and store width explicitly before reading the bytes at its representative.
    pc = 0x50bd7
    m.setreg("rip",pc)
    ins = Instruction(pc,raw[pc:pc+15])
    if m.cpu.processing(ins)!=EXCEPTION.NO_FAULT or m.get("rip")!=0x50bdc:
        raise ValueError("unexpected wire tag instruction")
    [(cell,_)] = ins.getStoreAccess()
    if cell.getSize()!=16:
        raise ValueError("wire tag width")
    equal(m,[cell.getLeaAst(),m.mem(cell.getAddress(),16)],[dest+size,tag],"wire tag store")
    run(m,0x50bdc,RETURN,SNOW,())
    equal(m,[register("rax"),register("rsp"),*[register(r) for r in preserved]],
          [size+16,a.bv(STACK+8,64),*preserved.values()],"Snow seal return")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    path = parser.parse_args().service
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    relocations = subprocess.check_output(["readelf","-rW",path],text=True)
    for slot,target in SLOTS.items():
        if not re.search(rf"^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}$",relocations,re.M):
            raise ValueError("unexpected helper relocation")
    check(raw)
    rejected = []
    for addr,old,new,label in (
            (0x50bcd,0x76,0x72,"tag capacity"),(0x50bdb,0x1f,0x5f,"wire tag store"),
            (0x50bdf,16,15,"Snow seal return")):
        changed = bytearray(raw)
        assert changed[addr]==old
        changed[addr]=new
        try:
            check(bytes(changed))
        except ValueError as exc:
            if not str(exc).startswith(label):
                raise
        else:
            raise ValueError("accepted changed Snow seal")
        rejected.append(hex(addr))
    sources = ("encrypt_result.py","decrypt_decision.py","chacha_block.py","entropy.py")
    print(json.dumps(dict(service_sha256=digest,returned_tag_bytes=16,rejected_mutations=rejected,
          inputs_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in sources}),indent=2))
