"""Check the measured detached AEAD length-block and Poly1305 tag handoffs."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

from triton import MemoryAccess
from chacha_block import HERE, Machine, STACK, STATE, OUTPUT, equal

CPU = 0x9b2029
RELOCS = {0x9b1938:0x56e20, 0x9b1ec8:0xa8023, 0x9b1aa0:0x56de0, 0x9b1698:0x55cf0}


def run(m,pc,stop):
    for count in range(2000):
        if pc==stop:
            return count
        if not any(lo<=pc<hi for lo,hi in ((0x53ec2,0x53f11),(0x54931,0x54987),
                    (0x56c40,0x56e27),(0xa8023,0xa8055))):
            raise ValueError("unexpected AEAD handoff path")
        pc=m.step(pc)
    raise ValueError("AEAD handoff exceeded instruction bound")


def check(raw,opening):
    m=Machine(raw)
    frame=STACK-8
    m.setreg("rsp",frame)
    m.setreg("df",0)
    m.put(CPU,1,1)
    for slot,target in RELOCS.items():
        m.put(slot,8,target)
    m.setreg("rbx" if opening else "r14",STATE)
    m.setreg("r15" if opening else "r12",CPU)
    addr=frame+(0x18 if opening else 0x20)
    aad=m.a.variable(m.cpu.symbolizeMemory(MemoryAccess(addr,8)))
    length=m.a.variable(m.cpu.symbolizeRegister(m.r.r14 if opening else m.r.r15))
    m.put(frame+0x38,8,OUTPUT)
    pc=0x53ec2 if opening else 0x54931
    count=run(m,pc,0x551e0)
    if (m.get("rdi"),m.get("rsi"),m.get("edx"))!=(STATE,frame+0x40,0):
        raise ValueError("incorrect length block destination or mode")
    equal(m,[m.mem(frame+0x40,16)],[m.a.concat([length,aad])],"AEAD length block")
    # Instantiate the backend update contract with an arbitrary post-state.
    state=[]
    for i in range(0,0x240,8):
        state.append(m.a.variable(m.cpu.symbolizeMemory(MemoryAccess(STATE+i,8))))
    pc=m.ret()
    count+=run(m,pc,0x55cf0)
    private=m.get("rsi")
    expected=frame if opening else OUTPUT+1
    if m.get("rdi")!=expected or private+0x240>frame or private%32:
        raise ValueError("incorrect tag or private state address")
    equal(m,[m.mem(private+i*8,8) for i in range(len(state))],state,"backend state copy")
    tag=m.a.variable(m.cpu.symbolizeMemory(MemoryAccess(expected,16)))
    # The AVX2 finalizer's postcondition fixes the tag; its input storage can
    # change before the wrapper wipes it. Quantify over every such state.
    for i in range(0,0x240,8):
        m.cpu.symbolizeMemory(MemoryAccess(private+i,8))
    pc=m.ret()
    count+=run(m,pc,0x53f11 if opening else 0x54987)
    equal(m,[m.mem(expected,16)],[tag],"caller tag")
    equal(m,[m.mem(private+i,8) for i in range(0,0x240,8)],[m.a.bv(0,64)]*72,"finalizer scratch wipe")
    if m.get("rax")!=expected or m.get("rsp")!=frame:
        raise ValueError("bad AEAD finalizer return")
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
    for slot,target in RELOCS.items():
        if not re.search(rf"^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}$",relocs,re.M):
            raise ValueError("incorrect AEAD relocation")
    result=dict(service_sha256=digest,decrypt_instructions=check(raw,True),encrypt_instructions=check(raw,False))
    changed=bytearray(raw)
    if changed[0x53ed0]!=0x48:
        raise ValueError("unexpected length mutation site")
    changed[0x53ed0]=0x40
    try:
        check(bytes(changed),True)
    except ValueError as exc:
        if not str(exc).startswith("AEAD length block"):
            raise
    else:
        raise ValueError("accepted corrupted length block")
    result["rejected_mutation"]="0x53ed0"
    result["inputs_sha256"]={name:hashlib.sha256((HERE/name).read_bytes()).hexdigest()
                             for name in ("poly1305_handoff.py","chacha_block.py","entropy.py")}
    print(json.dumps(result,indent=2))
