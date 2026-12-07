"""Check the SHA-NI compression path of the measured x86 service."""
import argparse
import ctypes
import hashlib
import json
import re
import struct
import subprocess
import tempfile
from pathlib import Path

from triton import EXCEPTION, Instruction, MemoryAccess
from chacha_block import HERE, Machine, OUTPUT, STACK, STATE, equal
from chacha_bulk import reg, set_reg
from decrypt_decision import branch, run

START, HEADER, NEXT, EXIT, RET = 0x60550,0x605b0,0x608d9,0x608e6,0x6090b
TABLE, END_TABLE = 0xb5520,0xb5630
SPEC = HERE.parents[1]/"experiments/static-sha256/sha256_spec.ml"
K = [int(k,16) for k in re.findall(r"0x[0-9a-f]{8}",SPEC.read_text().split("let sha256_ch")[0])]
ABEF, CDGH = (5,4,1,0),(7,6,3,2)


def lanes(m,r):
    return [m.a.extract(i+31,i,r) for i in range(0,128,32)]


def install(m,r,words):
    parent = m.cpu.getParentRegister(r)
    value = m.a.zx(parent.getBitSize()-128,m.a.concat(words[::-1]))
    set_reg(m,parent.getName(),value)


def small(m,x,second):
    p,q,s = (17,19,10) if second else (7,18,3)
    return m.a.bvror(x,m.a.bv(p,32))^m.a.bvror(x,m.a.bv(q,32))^m.a.bvlshr(x,m.a.bv(s,32))


def setup(raw):
    m = Machine(raw)
    m.setreg("rdi",STATE)
    m.setreg("rsi",OUTPUT)
    for r in (m.r.rdi,m.r.rsi):
        m.cpu.symbolizeRegister(r)
    m.setreg("rsp",STACK)
    m.put(STACK,8,0x61000000)
    m.cpu.setConcreteMemoryAreaValue(TABLE,raw[TABLE:END_TABLE])
    iv = [m.a.variable(m.cpu.symbolizeMemory(MemoryAccess(STATE+i,4))) for i in range(0,32,4)]
    return m,iv


def vector_step(m,pc,reads,writes=()):
    m.setreg("rip",pc)
    ins = Instruction(pc,m.raw[pc:pc+15])
    m.cpu.disassembly(ins)
    if ins.getDisassembly().startswith("pblendw "):
        dst,src,mask=ins.getOperands()
        if not all(r.getName().startswith("xmm") for r in (dst,src)):
            raise ValueError("unsupported blend operands")
        vectors=[m.cpu.getRegisterAst(r) for r in (dst,src)]
        pieces=[m.a.extract(16*i+15,16*i,vectors[(mask.getValue()>>i)&1]) for i in range(8)]
        install(m,dst,lanes(m,m.a.concat(pieces[::-1])))
        return pc+ins.getSize()
    if m.cpu.processing(ins)!=EXCEPTION.NO_FAULT or m.get("rip")!=pc+ins.getSize():
        raise ValueError(f"unexpected instruction at {pc:#x}: {ins}")
    for r,_ in ins.getWrittenRegisters():
        if r.getName()!="rip" and not r.getName().startswith(("xmm","ymm","zmm")):
            raise ValueError("unexpected scalar write")
    for accesses,ranges in ((ins.getLoadAccess(),reads),(ins.getStoreAccess(),writes)):
        for cell,_ in accesses:
            addr=cell.getAddress()
            for lo,hi in ranges:
                if lo<=addr<=hi-cell.getSize():
                    base={STATE:"rdi",OUTPUT:"rsi"}.get(lo)
                    expected=reg(m,base)+addr-lo if base else m.a.bv(addr,64)
                    equal(m,[cell.getLeaAst()],[expected],"vector memory operand")
                    break
            else:
                raise ValueError("unexpected vector memory access")
    return pc+ins.getSize()


def sequence(m,pc,end,reads,writes=()):
    while pc<end:
        pc=vector_step(m,pc,reads,writes)
    if pc!=end:
        raise ValueError("misaligned cut")


def check(raw):
    if len(K)!=64:
        raise ValueError("incorrect SHA-256 reference constants")
    m,iv=setup(raw)
    a=m.a
    state_ptr,block_ptr=reg(m,"rdi"),reg(m,"rsi")
    blocks=a.zx(7,a.variable(m.cpu.newSymbolicVariable(57)))
    set_reg(m,"rdx",blocks)
    m.put(0x9b202b,1,1)
    saved_names=("rbx","rbp","r12","r13","r14","r15")
    saved=[a.variable(m.cpu.symbolizeRegister(getattr(m.r,r))) for r in saved_names]
    run(m,0x5d950,START,((0x5d950,0x5d978),(0x60528,START)),((STACK-0x180,STACK),))
    equal(m,[reg(m,r) for r in (*saved_names,"rsp","rdi","rsi","rdx")],
          saved+[a.bv(STACK,64),state_ptr,block_ptr,blocks],"cached dispatch")
    sequence(m,START,0x60577,((STATE,STATE+32),))
    abef=[iv[i] for i in ABEF]
    cdgh=[iv[i] for i in CDGH]
    equal(m,lanes(m,reg(m,"xmm13"))+lanes(m,reg(m,"xmm12")),abef+cdgh,"entry shuffle")
    run(m,0x60577,0x6057a,((START,HEADER),),())
    branch(m,0x6057a,blocks==0,EXIT,0x60580,(),"empty block slice")
    run(m,0x60580,0x60587,((START,HEADER),),())
    equal(m,[reg(m,"rdx")],[block_ptr+blocks*64],"slice end")
    sequence(m,0x60587,HEADER,((TABLE,END_TABLE),))
    constants=[reg(m,r) for r in ("xmm5","xmm9","xmm10","xmm11")]
    # At each header only the chaining words, constant registers, and current
    # input pointer are live. Quantify over the other vector registers.
    for i in (0,1,2,3,4,6,7,8,14,15):
        m.cpu.symbolizeRegister(getattr(m.r,f"xmm{i}"))
    initial_abef,initial_cdgh=abef,cdgh
    message=[a.concat([m.arbitrary(OUTPUT+4*i+j) for j in range(4)]) for i in range(16)]
    pc=HEADER
    rounds=0
    while pc<NEXT:
        ins=Instruction(pc,raw[pc:pc+15])
        m.cpu.disassembly(ins)
        op=ins.getDisassembly().split()[0]
        if not op.startswith("sha256"):
            pc=vector_step(m,pc,((OUTPUT,OUTPUT+64),(TABLE,END_TABLE)))
            continue
        dst,src=ins.getOperands()
        if not all(r.getName().startswith("xmm") and r.getBitSize()==128 for r in (dst,src)):
            raise ValueError("unsupported SHA operands")
        left,right=[lanes(m,m.cpu.getRegisterAst(r)) for r in (dst,src)]
        if op=="sha256msg1":
            following=left[1:]+right[:1]
            out=[x+small(m,y,False) for x,y in zip(left,following)]
        elif op=="sha256msg2":
            out=[]
            for i,x in enumerate(left):
                out.append(x+small(m,(right[2:]+out)[i],True))
            # Cut at each schedule quartet so all later uses are checked for
            # arbitrary words satisfying the previously established recurrence.
            expected=[]
            for _ in range(4):
                w=message+expected
                expected.append(w[-16]+small(m,w[-15],False)+w[-7]+small(m,w[-2],True))
            equal(m,out,expected,"message recurrence")
            out=[a.variable(m.cpu.newSymbolicVariable(32)) for _ in range(4)]
            message.extend(out)
        elif op=="sha256rnds2":
            # Intel's two-round operation consumes CDGH, ABEF, and two
            # W+K words. Its old ABEF becomes CDGH after those two rounds.
            wk=lanes(m,reg(m,"xmm0"))[:2]
            equal(m,left+right+wk,cdgh+abef+[message[i]+K[i] for i in (rounds,rounds+1)],"two-round inputs")
            out=[a.variable(m.cpu.newSymbolicVariable(32)) for _ in range(4)]
            abef,cdgh=out,abef
            rounds+=2
        else:
            raise ValueError("unknown SHA instruction")
        install(m,dst,out)
        pc+=ins.getSize()
    if rounds!=64 or len(message)!=64 or pc!=NEXT:
        raise ValueError("incomplete compression")
    final_abef=[x+y for x,y in zip(initial_abef,abef)]
    final_cdgh=[x+y for x,y in zip(initial_cdgh,cdgh)]
    equal(m,lanes(m,reg(m,"xmm13"))+lanes(m,reg(m,"xmm12")),final_abef+final_cdgh,"feed forward")
    equal(m,[reg(m,r) for r in ("xmm5","xmm9","xmm10","xmm11")],constants,"next block constants")
    # Rebase at any reached block, with one current and zero or more later blocks.
    later=a.zx(7,a.variable(m.cpu.newSymbolicVariable(57)))
    base=a.variable(m.cpu.newSymbolicVariable(64))
    set_reg(m,"rsi",base)
    set_reg(m,"rdx",base+64+later*64)
    run(m,NEXT,0x608e0,((NEXT,EXIT),),())
    branch(m,0x608e0,later!=0,HEADER,EXIT,(),"block loop")
    equal(m,[reg(m,"rsi"),reg(m,"rdx")],[base+64,base+64+later*64],"block cursor")
    # The exit layout is shared by empty and nonempty inputs.
    final_abef,final_cdgh=[[a.variable(m.cpu.newSymbolicVariable(32)) for _ in range(4)] for _ in range(2)]
    for i in range(16):
        m.cpu.symbolizeRegister(getattr(m.r,f"xmm{i}"))
    install(m,m.r.xmm13,final_abef)
    install(m,m.r.xmm12,final_cdgh)
    sequence(m,EXIT,RET,(),((STATE,STATE+32),))
    restored=[None]*8
    for idx,x in zip(ABEF+CDGH,final_abef+final_cdgh):
        restored[idx]=x
    equal(m,[m.mem(STATE+4*i,4) for i in range(8)],restored,"exit shuffle")
    if m.step(RET)!=0x61000000 or m.get("rsp")!=STACK+8:
        raise ValueError("incorrect compression return")


def native(raw):
    with tempfile.TemporaryDirectory() as directory:
        root=Path(directory)
        # Preserve the RIP-relative displacement to the exact measured table.
        (root/"code").write_bytes(raw[START:RET+1])
        (root/"table").write_bytes(raw[TABLE:END_TABLE])
        (root/"check.S").write_text('.text\n.globl compress\ncompress:\n.incbin "code"\n.org '+
                                     str(TABLE-START)+'\n.incbin "table"\n.section .note.GNU-stack,"",@progbits\n')
        subprocess.run(["cc","-shared","-nostdlib","check.S","-o","check.so"],cwd=root,check=True)
        compress=ctypes.CDLL(str(root/"check.so")).compress
        compress.argtypes=[ctypes.c_void_p,ctypes.c_void_p,ctypes.c_size_t]
        compress.restype=None
        iv=(0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19)
        for size in (0,1,55,56,63,64,65,119,120,161,4097):
            data=bytes((i*31+7)%256 for i in range(size))
            padded=data+b"\x80"+bytes((55-size)%64)+struct.pack(">Q",size*8)
            buf=ctypes.create_string_buffer(b"X"+padded)
            state=(ctypes.c_uint32*8)(*iv)
            compress(state,None,0)
            if tuple(state)!=iv:
                raise ValueError("native empty block slice")
            compress(state,ctypes.addressof(buf)+1,len(padded)//64)
            if struct.pack(">8I",*state)!=hashlib.sha256(data).digest():
                raise ValueError("native SHA-256 compression")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    raw=parser.parse_args().service.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    if digest!=json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    check(raw)
    native(raw)
    rejected=[]
    for addr,reason in ((TABLE+16,"two-round inputs"),(0x60657,"message recurrence"),(0x608f1,"exit shuffle")):
        changed=bytearray(raw)
        changed[addr]^=1
        try:
            check(bytes(changed))
        except ValueError as exc:
            if not str(exc).startswith(reason):
                raise
        else:
            raise ValueError("accepted altered compression")
        rejected.append(hex(addr))
    sources=["sha256_blocks.py","chacha_bulk.py","chacha_block.py","decrypt_decision.py","entropy.py"]
    print(json.dumps(dict(service_sha256=digest,round_pairs=32,schedule_quartets=12,native_messages=11,
          spec_sha256=hashlib.sha256(SPEC.read_bytes()).hexdigest(),rejected_mutations=rejected,
          inputs_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in sources}),indent=2))
