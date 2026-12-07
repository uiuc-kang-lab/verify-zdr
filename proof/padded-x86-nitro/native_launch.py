"""Check the measured x86 worker's server handshake finish and transfer into Ready."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess

from triton import ARCH, EXCEPTION, Instruction, MemoryAccess, SOLVER_STATE, TritonContext

HERE = Path(__file__).resolve().parent


RELOCATIONS={0x9b1ec8:0xa8023,0x9b1918:0x65610,0x9b1d70:0x1d160,0x9b1dc0:0x1d165}


def verify(raw):
    cpu = TritonContext(ARCH.X86_64)
    reg, ast = cpu.registers, cpu.getAstContext()
    stack, started, ready, first, second = (0x41000008,0x51001000,0x51002000,0x51003000,0x51004000)
    frame = stack-48-0x478
    state = frame+0x10
    pc = 0x1ba20
    assumptions = []
    guards = []
    calls = []

    def load(addr, size=1):
        return cpu.getMemoryAst(MemoryAccess(addr,size))

    def store(addr, size, value):
        cpu.assignSymbolicExpressionToMemory(cpu.newSymbolicExpression(value),MemoryAccess(addr,size))

    def fresh(addr,size,example=0):
        cell=MemoryAccess(addr,size)
        cpu.setConcreteMemoryValue(cell,example)
        return ast.variable(cpu.symbolizeMemory(cell))

    def require(proposition,what):
        counterexample=ast.lnot(proposition)
        if assumptions:
            counterexample=ast.land([*assumptions,counterexample])
        _,status,_=cpu.getModel(counterexample,status=True)
        if status!=SOLVER_STATE.UNSAT:
            raise ValueError(what)

    def step():
        nonlocal pc
        cpu.setConcreteRegisterValue(reg.rip,pc)
        ins=Instruction(pc,raw[pc:pc+15])
        if cpu.processing(ins)!=EXCEPTION.NO_FAULT:
            raise ValueError("unsupported instruction")
        for cell,_ in ins.getLoadAccess()+ins.getStoreAccess():
            addr=cell.getLeaAst()
            if addr is not None and addr.isSymbolized():
                require(addr==ast.bv(cell.getAddress(),addr.getBitvectorSize()),"data-dependent memory address")
        pc=cpu.getConcreteRegisterValue(reg.rip)
        return ins

    def until(end):
        while pc!=end:
            old=pc
            ins=step()
            mnemonic=ins.getDisassembly().split()[0]
            if pc!=old+ins.getSize() or pc>end or mnemonic.startswith("j") or mnemonic in ("call","ret"):
                raise ValueError("unexpected control transfer")

    def args(**expected):
        for name,value in expected.items():
            word=ast.bv(value,64) if isinstance(value,int) else value
            require(cpu.getRegisterAst(getattr(reg,name))==word,"wrong "+name+" at "+hex(pc))

    def call(site,dest):
        nonlocal pc
        until(site)
        ins=step()
        if pc!=dest or not ins.getDisassembly().startswith("call "):
            raise ValueError(f"different callee at {site:#x}: {pc:#x}, expected {dest:#x}")
        require(cpu.getRegisterAst(reg.rip)==ast.bv(dest,64),"symbolic callee")
        rsp=cpu.getConcreteRegisterValue(reg.rsp)
        require(load(rsp,8)==ast.bv(site+ins.getSize(),64),"different return")
        pc=site+ins.getSize()
        cpu.setConcreteRegisterValue(reg.rsp,rsp+8)
        for name in ("rax","rcx","rdx","rsi","rdi","r8","r9","r10","r11"):
            cpu.symbolizeRegister(getattr(reg,name))
        for i in range(16):
            cpu.symbolizeRegister(getattr(reg,"xmm"+str(i)))
        for name in ("zf","sf","cf","of","pf","af"):
            cpu.symbolizeRegister(getattr(reg,name))
        calls.append(hex(site))

    def copy(site,dst,src,size):
        until(site)
        args(rdi=dst,rsi=src,rdx=size)
        call(site,0xa8023)
        for n in range(size):
            store(dst+n,1,load(src+n))

    def gate(site,on_success,target,success_taken=False):
        nonlocal pc
        until(site)
        ins=Instruction(pc,raw[pc:pc+15])
        cpu.disassembly(ins)
        jump,addr=ins.getDisassembly().split()
        if jump not in ("je","jne") or int(addr,16)!=target:
            raise ValueError("different failure edge")
        zf=cpu.getRegisterAst(reg.zf)
        require((zf==ast.bv(int((jump=="je")==success_taken),1))==on_success,"wrong acceptance predicate at "+hex(site))
        pc=target if success_taken else pc+ins.getSize()
        guards.append(hex(site))

    def equals_bytes(addr,expected):
        diffs=[ast.distinct(load(addr+k),word) for k,word in enumerate(expected)]
        require(ast.lnot(ast.lor(diffs)),"transport bytes at "+hex(addr))

    for name,value in dict(rsp=stack,rsi=started,rdi=ready,rdx=first,r8=second,rcx=48).items():
        cpu.setConcreteRegisterValue(getattr(reg,name),value)
    length=ast.variable(cpu.symbolizeRegister(reg.rcx))
    for slot,dest in RELOCATIONS.items():
        cpu.setConcreteMemoryValue(MemoryAccess(slot,8),dest)
    original=[fresh(started+0x18+k,1) for k in range(0x1a0)]
    caps=fresh(started+0x278,8)
    copy(0x1ba4e,state,started+0x18,0x1a0)
    gate(0x1ba58,length==ast.bv(48,64),0x1bb43)
    until(0x1ba73)
    args(rsi=state,rdx=first,rcx=48,rdi=frame+0x1b0)
    equals_bytes(state,original)
    call(0x1ba73,0x16980)
    after_read=[fresh(state+k,1) for k in range(0x1a0)]
    tag=fresh(frame+0x1b0,1)
    size=fresh(frame+0x1b8,8)
    gate(0x1ba80,tag==ast.bv(0,8),0x1bb43)
    gate(0x1ba8f,size==ast.bv(0,64),0x1bb43)
    until(0x1baa0)
    args(rdi=frame,rsi=state,rdx=second)
    equals_bytes(state,after_read)
    call(0x1baa0,0x160e0)
    after_write=[fresh(state+k,1) for k in range(0x1a0)]
    tag=fresh(frame,1)
    size=fresh(frame+8,8,48)
    gate(0x1baa9,tag==ast.bv(0,8),0x1bb43)
    gate(0x1bab5,size==ast.bv(48,64),0x1bb43)
    copy(0x1bacd,frame+0x1b0,state,0x1a0)
    gate(0x1badb,after_write[0x153]==ast.bv(6,8),0x1bb80)
    copy(0x1baf3,frame+0x350,state,0x123)
    gate(0x1bb05,after_write[0x123]!=ast.bv(2,8),0x1bb4d)
    copy(0x1bb1f,ready,frame+0x350,0x123)
    until(0x1bb41)
    equals_bytes(ready,after_write[:0x128])
    require(load(ready+0x128,8)==caps,"lost limits")
    # Follow all document lengths that can fit the canonical NSM response.
    # The offer encoder and allocator receive the actual symbolic length.
    inner_calls=calls.copy()
    pc=0x14821
    base=0x62001000
    cpu.setConcreteRegisterValue(reg.rsp,base)
    stream=base+0x50
    one,two=base+0x140,base+0x170
    scratch=base+0x228
    result=base+0x4a8
    nonce=base+0xd0
    until(0x14841)
    args(rdi=scratch,rsi=stream,rdx=nonce,rcx=32,r8=32)
    call(pc,0x1b3c0)
    challenge=[fresh(nonce+k,1) for k in range(32)]
    tag=fresh(scratch,1)
    size=fresh(scratch+8,8)
    gate(0x1484e,tag!=ast.bv(1,8),0x14879,True)
    gate(0x14882,size==ast.bv(32,64),0x1491e)
    until(0x148b1)
    args(rdi=scratch,rsi=base+0x58,rdx=nonce,rcx=base+0x1a0,r8=16392,r9=61440)
    equals_bytes(nonce,challenge)
    call(pc,0x1afe0)
    for k in range(0x280):
        fresh(scratch+k,1)
    doc_size=fresh(scratch+16,8,4493)
    assumptions.append(ast.bvule(doc_size,ast.bv(12262,64)))
    saved=[load(scratch+k) for k in range(0x280)]
    gate(0x148c2,load(scratch,8)!=ast.bv((1<<64)-1,64),0x14949)
    copy(0x148e5,base+0x5e8,scratch+16,0x270)
    until(0x1490d)
    require(cpu.getRegisterAst(reg.sf)==ast.bv(0,1),"overflowed offer allocation")
    ins=step()
    if ins.getDisassembly()!="jns 0x1495c" or pc!=0x1495c:
        raise ValueError("different offer size path")
    equals_bytes(base+0x5d8,saved)
    call(pc,0x1d165)
    until(0x14970)
    args(rdi=doc_size+176,rsi=1)
    call(pc,0x1d160)
    output=0x65001000
    cpu.setConcreteRegisterValue(reg.rax,output)
    gate(0x14979,ast.bv(output,64)!=ast.bv(0,64),0x14912)
    until(0x14a4c)
    args(rdi=output,rsi=doc_size+176,rdx=scratch)
    equals_bytes(scratch,saved[8:24]+saved[0x1b8:0x1d8]+saved[0x1f8:0x280])
    call(pc,0x65610)
    ok=cpu.getRegisterAst(reg.al)
    gate(0x14a57,ok!=ast.bv(0,8),0x14a7f)
    until(0x14a69)
    args(rdi=stream,rsi=output,rdx=doc_size+176,rcx=0x40b0)
    call(pc,0x1b4e0)
    ok=cpu.getRegisterAst(reg.al)
    gate(0x14a75,ok==ast.bv(255,8),0x14a97,True)
    until(0x14ad2)
    args(rdi=scratch,rsi=stream,rdx=one,rcx=48,r8=48)
    call(pc,0x1b3c0)
    received=[fresh(one+k,1) for k in range(48)]
    tag=fresh(scratch,1)
    size=fresh(scratch+8,8)
    gate(0x14adf,tag!=ast.bv(1,8),0x14aee,True)
    gate(0x14af7,size==ast.bv(48,64),0x14b78)
    copy(0x14b2c,scratch,base+0x5d8,0x280)
    until(0x14b52)
    args(rdi=result,rsi=scratch,rdx=one,rcx=48,r8=two)
    equals_bytes(one,received)
    equals_bytes(scratch,saved)
    call(pc,0x1ba20)
    returned=[fresh(result+k,1) for k in range(0x130)]
    emitted=[fresh(two+k,1) for k in range(48)]
    gate(0x14b63,returned[0x123]!=ast.bv(2,8),0x14bd5,True)
    copy(0x14bf5,base+0x860,result+8,0x11b)
    until(0x14c40)
    args(rdi=stream,rsi=two,rdx=48,rcx=48)
    equals_bytes(two,emitted)
    call(pc,0x1b4e0)
    status=cpu.getRegisterAst(reg.al)
    gate(0x14c47,status==ast.bv(255,8),0x14c6f,True)
    # Each ordinary successful allocation may initialize its own descriptor.
    for site,dest,slot,size in [
            (0x14c7c,0x14e10,0xa0,0x4029),(0x14c95,0x4ee00,0xb8,0x4015),
            (0x14ca5,0x4ee00,0xf8,0x4011),(0x14cb5,0x4ee00,0x110,0xf00a),
            (0x14cc5,0x4ee00,0x128,0xf00e),(0x14cd5,0x14e10,0x4a8,0xf022)]:
        until(site)
        args(rdi=base+slot,rsi=size)
        call(site,dest)
        for k in range(24):
            fresh(base+slot+k,1)
    copy(0x14cf2,scratch,base+0x858,0x130)
    until(0x14d6e)
    args(rdi=scratch,rsi=stream)
    equals_bytes(scratch,returned)
    call(pc,0x19b40)
    return {"read_call":inner_calls[1],"write_call":inner_calls[2],"checked_guards":guards,
            "challenge_read":"0x14841","start_call":"0x148b1","offer_encode":"0x14a4c","offer_write":"0x14a69",
            "document_byte_range":[0,12262],"started_argument_bytes":len(saved),"first_frame_read":"0x14ad2","server_finish":"0x14b52","second_frame_write":"0x14c40",
            "application_call":"0x14d6e","frame_payload_bytes":48,"ready_argument_bytes":len(returned),
            "started_state_bytes":len(original),"ready_transport_bytes":0x128,"trailing_limit_bytes":8}


def check(service):
    raw=service.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    if digest!=json.loads((HERE/"worker-evidence.json").read_bytes())["service_sha256"]:
        raise ValueError("different measured service")
    phoff=struct.unpack_from("<Q",raw,32)[0]
    stride,count=struct.unpack_from("<HH",raw,54)
    headers=[struct.unpack_from("<II6Q",raw,phoff+i*stride) for i in range(count)]
    if not any(kind==1 and flags==5 and off==addr and addr<=0x14821 and addr+size>=0x1bb80
               for kind,flags,off,addr,_,size,_,_ in headers):
        raise ValueError("different executable segment mapping")
    relocations=subprocess.check_output(["readelf","-rW",service],text=True)
    for slot,dest in RELOCATIONS.items():
        if not re.search(rf"^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{dest:x}$",relocations,re.M):
            raise ValueError("different call relocation")
    names=subprocess.check_output(["nm","-nC",service],text=True)
    for address,suffix in [(0xa8023," memcpy"),(0x16980,"handshake::Crypto>::read"),
                           (0x160e0,"handshake::Crypto>::write_empty")]:
        if not any(line.startswith(f"{address:016x} ") and line.endswith(suffix) for line in names.splitlines()):
            raise ValueError("different handshake call")
    result=verify(raw)
    rejected=[]
    for offset,old,new,reason in [
            (0x1ba9c,0x10,0x18,"wrong rsi at 0x1baa0"),
            (0x1bab4,0x30,0x2f,"wrong acceptance predicate at 0x1bab5"),
            (0x1bb36,0x78,0x70,"lost limits"),
            (0x14c32,0x70,0x40,"wrong rsi at 0x14c40"),
            (0x14ce6,0x58,0x60,"wrong rsi at 0x14cf2")]:
        if raw[offset]!=old:
            raise ValueError("changed mutation anchor "+hex(offset))
        try:
            verify(raw[:offset]+bytes([new])+raw[offset+1:])
        except ValueError as exc:
            if str(exc)!=reason:
                raise
            rejected.append({"offset":hex(offset),"reason":reason})
        else:
            raise ValueError("accepted wrong handoff "+hex(offset))
    return dict(result,service_sha256=digest,rejected_operand_changes=rejected,
                checker_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    print(json.dumps(check(cli.parse_args().service),indent=2,sort_keys=True))
