"""Verify the measured one-shot SHA-256 entry used by the evidence serializers."""
import argparse
import ctypes
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path

from triton import EXCEPTION, Instruction, MemoryAccess
from chacha_block import HERE, Machine, OUTPUT, STACK, equal
from chacha_bulk import reg, set_reg
from decrypt_decision import RETURN, run

ENTRY, COPY, COMPRESS, ZERO = 0x1cd60,0xa8023,0x5d950,0xa807a
AFTER_COPY, OUTPUT_CODE, END = 0x1cdfa,0x1cf62,0x1cfd7
FRAME = STACK-0x148
ROUTINE = ((ENTRY,END),)
LOCALS = ((FRAME-8,STACK-40),)
RELOCS = {0x9b1310:COMPRESS,0x9b1490:ZERO,0x9b1ec8:COPY}
IV = (0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19)
SAVED = ("rbx","r12","r13","r14","r15")


def word(m,address,width):
    return m.a.variable(m.cpu.symbolizeMemory(MemoryAccess(address,width)))


def store(m,address,value):
    m.cpu.assignSymbolicExpressionToMemory(m.cpu.newSymbolicExpression(value),
                                           MemoryAccess(address,value.getBitvectorSize()//8))


def setup(raw):
    m=Machine(raw)
    for slot,target in RELOCS.items():
        m.put(slot,8,target)
    m.cpu.setConcreteMemoryAreaValue(0xba7e0,raw[0xba7e0:0xba800])
    m.put(STACK,8,RETURN)
    return m


def prefix(raw,full):
    m=setup(raw)
    a=m.a
    # The SHA-256 length field admits byte strings shorter than 2^61 bytes.
    n=a.variable(m.cpu.newSymbolicVariable(55))
    q=a.zx(9,a.ite(n==0,a.bv(1,55),n)) if full else a.bv(0,64)
    t=a.zx(58,a.variable(m.cpu.newSymbolicVariable(6)))
    src=a.variable(m.cpu.symbolizeRegister(m.r.rsi))
    dest=a.variable(m.cpu.symbolizeRegister(m.r.rdi))
    set_reg(m,"rdx",q*64+t)
    m.setreg("rsp",STACK)
    saved=[a.variable(m.cpu.symbolizeRegister(getattr(m.r,r))) for r in SAVED]
    # The prologue saves the caller registers immediately below its return address.
    for offset in range(0,0x120,8):
        word(m,FRAME+offset,8)
    run(m,ENTRY,COMPRESS if full else COPY,ROUTINE,((FRAME-8,STACK),))
    state=[a.bv(x,32) for x in IV]
    equal(m,[m.mem(FRAME+4*i,4) for i in range(8)],state,"initial hash state")
    if full:
        equal(m,[reg(m,r) for r in ("rdi","rsi","rdx")],[a.bv(FRAME,64),src,q],"whole input blocks")
        state=[word(m,FRAME+4*i,4) for i in range(8)]
        pc=m.ret()
        run(m,pc,COPY,ROUTINE,LOCALS)
    equal(m,[reg(m,r) for r in ("rdi","rsi","rdx")],[a.bv(FRAME+0x28,64),src+64*q,t],"remaining input bytes")
    # The linked memcpy theorem writes exactly t bytes of the source suffix.
    pc=m.ret()
    if pc!=AFTER_COPY or m.get("rsp")!=FRAME:
        raise ValueError("wrong continuation after input copy")
    equal(m,[reg(m,"rbx"),reg(m,"r12"),m.mem(FRAME+0x20,8)],[dest,t,q],"saved digest arguments")
    equal(m,[m.mem(FRAME+4*i,4) for i in range(8)],state,"hash state at padding")
    equal(m,[m.mem(STACK-40+8*i,8) for i in range(5)],saved,"saved caller registers")


def padding(raw,t):
    m=setup(raw)
    a=m.a
    m.setreg("rsp",FRAME)
    m.setreg("r12",t)
    dest=a.variable(m.cpu.symbolizeRegister(m.r.rbx))
    # Every local byte may initially differ, including the unused buffer suffix.
    for i in range(0,0x120,8):
        word(m,FRAME+i,8)
    q=a.zx(9,a.variable(m.cpu.newSymbolicVariable(55)))
    store(m,FRAME+0x20,q)
    state=[m.mem(FRAME+4*i,4) for i in range(8)]
    tail=[m.mem(FRAME+0x28+i) for i in range(t)]
    length=(q*64+t)*8
    big_endian=[a.extract(63-i*8,56-i*8,length) for i in range(8)]
    expected=tail+[a.bv(128,8)]+[a.bv(0,8)]*((55-t)%64)+big_endian
    pc=AFTER_COPY
    if t<63:
        run(m,pc,ZERO,ROUTINE,LOCALS)
        buffer_end=FRAME+0x98+64
        if (m.get("rdi"),m.get("esi"),m.get("rdx"))!=(FRAME+0x98+t+1,0,63-t):
            raise ValueError("incorrect padding clear")
        run(m,ZERO,0x1cedf,((ZERO,0xa810a),),((FRAME+0x98+t+1,buffer_end),))
        pc=0x1cedf
    for offset in range(0,len(expected),64):
        run(m,pc,COMPRESS,ROUTINE,LOCALS)
        state_ptr=m.get("rdi")
        src=m.get("rsi")
        if (state_ptr,src,m.get("rdx"))!=(FRAME+0x70,FRAME+(0xe0 if offset else 0x98),1):
            raise ValueError("incorrect padding block arguments")
        m.equal(src,expected[offset:offset+64],"SHA-256 padding bytes")
        equal(m,[m.mem(state_ptr+4*i,4) for i in range(8)],state,"padding chaining words")
        state=[word(m,state_ptr+4*i,4) for i in range(8)]
        pc=m.ret()
    run(m,pc,OUTPUT_CODE,ROUTINE,LOCALS)
    equal(m,[reg(m,"rbx"),reg(m,"rsp")],[dest,a.bv(FRAME,64)],"digest output destination")
    equal(m,[m.mem(FRAME+0x70+4*i,4) for i in range(8)],state,"final hash state")


def output(raw):
    m=setup(raw)
    m.setreg("rsp",FRAME)
    m.setreg("rbx",OUTPUT)
    dest=m.a.variable(m.cpu.symbolizeRegister(m.r.rbx))
    saved=[word(m,STACK-40+i*8,8) for i in range(5)]
    state=[word(m,FRAME+0x70+4*i,4) for i in range(8)]
    pc=OUTPUT_CODE
    # Check the symbolic address of each output store before observing its bytes
    # at the concrete representative chosen by the symbolic execution backend.
    for site,offset in ((0x1cf90,0),(0x1cfc1,16)):
        run(m,pc,site,ROUTINE,())
        m.setreg("rip",site)
        ins=Instruction(site,m.raw[site:site+15])
        if m.cpu.processing(ins)!=EXCEPTION.NO_FAULT or ins.getLoadAccess():
            raise ValueError("unexpected digest output instruction")
        [(cell,_)]=ins.getStoreAccess()
        if cell.getSize()!=16 or cell.getAddress()!=OUTPUT+offset:
            raise ValueError("incorrect digest output extent")
        equal(m,[cell.getLeaAst()],[dest+offset],"digest output address")
        pc=m.get("rip")
    run(m,pc,RETURN,ROUTINE,())
    expected=[m.a.extract(bit+7,bit,w) for w in state for bit in (24,16,8,0)]
    m.equal(OUTPUT,expected,"digest byte order")
    equal(m,[reg(m,r) for r in SAVED],saved,"digest caller registers")
    if m.get("rsp")!=STACK+8:
        raise ValueError("incorrect digest return")


def native(raw):
    # Keep measured RIP-relative layout and let the loader relocate the three
    # helper slots to the corresponding extracted routines.
    spans=((ENTRY,END),(COMPRESS,0x5d978),(0x60528,0x6090c),(COPY,0xa8055),
           (ZERO,0xa813e),(0xb5520,0xb5630),(0xba7e0,0xba800))
    with tempfile.TemporaryDirectory() as directory:
        root=Path(directory)
        asm=[".text",".p2align 5",".globl digest","digest:","image:"]
        for lo,hi in spans:
            name=f"part-{lo:x}"
            (root/name).write_bytes(raw[lo:hi])
            asm.extend([f".org image+{lo-ENTRY}",f'.incbin "{name}"'])
        for slot,target in sorted(RELOCS.items()):
            asm.extend([f".org image+{slot-ENTRY}",f".quad image+{target-ENTRY}"])
        asm.extend([f".org image+{0x9b202b-ENTRY}",".byte 1",'.section .note.GNU-stack,"",@progbits'])
        (root/"digest.S").write_text("\n".join(asm)+"\n")
        subprocess.run(["cc","-shared","-nostdlib","-Wl,-z,notext","digest.S","-o","digest.so"],cwd=root,check=True)
        fn=ctypes.CDLL(str(root/"digest.so")).digest
        fn.argtypes=[ctypes.c_void_p,ctypes.c_void_p,ctypes.c_size_t]
        fn.restype=None
        sizes=(*range(128),161,4097,16425,61474)
        for size in sizes:
            data=bytes((i*37+size)%256 for i in range(size))
            src=ctypes.create_string_buffer(b"X"+data)
            out=ctypes.create_string_buffer(b"Y"*34,34)
            fn(ctypes.addressof(out)+1,ctypes.addressof(src)+1,size)
            if out.raw!=b"Y"+hashlib.sha256(data).digest()+b"Y" or src.raw[1:-1]!=data:
                raise ValueError("native digest or buffer boundary differs")
        return len(sizes)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    path=parser.parse_args().service
    raw=path.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    if digest!=json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    relocations=subprocess.check_output(["readelf","-rW",path],text=True)
    for slot,target in RELOCS.items():
        if not re.search(rf"^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}$",relocations,re.M):
            raise ValueError("different digest helper relocation")
    for full in (False,True):
        prefix(raw,full)
    for t in range(64):
        padding(raw,t)
    output(raw)
    native_cases=native(raw)
    rejected=[]
    for addr,proof,args,label in ((0xba7e0,prefix,(False,),"initial hash state"),
                                  (0x1cebb,padding,(55,),"SHA-256 padding bytes"),
                                  (0x1cf78,output,(),"digest byte order")):
        changed=bytearray(raw)
        changed[addr]^=1
        try:
            proof(bytes(changed),*args)
        except ValueError as exc:
            if not str(exc).startswith(label):
                raise
        else:
            raise ValueError("accepted changed digest")
        rejected.append(hex(addr))
    sources=("sha256_digest.py","chacha_block.py","chacha_bulk.py","decrypt_decision.py","entropy.py",
             "sha256-blocks-evidence.json","memcpy-evidence.json")
    for name in ("sha256-blocks-evidence.json","memcpy-evidence.json"):
        contract=json.loads((HERE/name).read_bytes())
        if contract["service_sha256"]!=digest or any(
                hashlib.sha256((HERE/f).read_bytes()).hexdigest()!=h for f,h in contract["inputs_sha256"].items()):
            raise ValueError("different supporting contract")
    print(json.dumps(dict(native_cases=native_cases,service_sha256=digest,entry=hex(ENTRY),one_padding_block=56,two_padding_blocks=8,
          maximum_bytes=(1<<61)-1,rejected_mutations=rejected,
          inputs_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in sources}),indent=2))
