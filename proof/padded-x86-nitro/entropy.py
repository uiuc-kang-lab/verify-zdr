"""Replay the measured responder's 32-byte draws and verify its x86 cursor arithmetic."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess

from request_wire import trace
from triton import ARCH, EXCEPTION, Instruction, MemoryAccess, MODE, SOLVER_STATE, TritonContext

HERE = Path(__file__).resolve().parent
RANDOM = 0x8000000000000006
STACK, PROVIDER, RNG = 0x51008008, 0x52000000, 0x53000000
RELOCS = {
    0x9ac2e8: 0x21ee0, 0x9acaf0: 0x21c20, 0x9b18c8: 0x4f3f0,
    0x9b1650: 0x21700, 0x9b1dc0: 0x1d165, 0x9b1360: 0x1d148,
    0x9b1320: 0x4fd20, 0x9b1b58: 0x4fbd0, 0x9b1e88: 0x4f700,
    0x9b1db8: 0x22390, 0x9b1ec8: 0xa8023, 0x9b1958: 0x4ee80, 0x9b1c90: 0x1d150,
}


class Machine:
    def __init__(self, raw):
        self.raw = raw
        self.cpu = TritonContext(ARCH.X86_64)
        self.cpu.setMode(MODE.AST_OPTIMIZATIONS, True)
        self.cpu.setMode(MODE.CONSTANT_FOLDING, True)
        self.r = self.cpu.registers
        self.a = self.cpu.getAstContext()
        for slot, target in RELOCS.items():
            self.put(slot, 8, target)

    def put(self, addr, size, value):
        self.cpu.setConcreteMemoryValue(MemoryAccess(addr,size), value)

    def mem(self, addr, size=1):
        return self.cpu.getMemoryAst(MemoryAccess(addr,size))

    def assign(self, addr, value):
        self.cpu.assignSymbolicExpressionToMemory(self.cpu.newSymbolicExpression(value),MemoryAccess(addr,1))

    def arbitrary(self, addr):
        return self.a.variable(self.cpu.symbolizeMemory(MemoryAccess(addr,1)))

    def setreg(self, name, value):
        self.cpu.setConcreteRegisterValue(getattr(self.r,name), value)

    def require(self, predicate, reason):
        _, status, _ = self.cpu.getModel(self.a.lnot(predicate),status=True)
        if status != SOLVER_STATE.UNSAT:
            raise ValueError(reason)

    def fixed(self, node):
        value = node.evaluate()
        if node.isSymbolized():
            self.require(node == self.a.bv(value,node.getBitvectorSize()), "data-dependent address or control flow")
        return value

    def get(self, name):
        return self.fixed(self.cpu.getRegisterAst(getattr(self.r,name)))

    def step(self, pc, check=True):
        self.setreg("rip",pc)
        ins = Instruction(pc,self.raw[pc:pc+15])
        if self.cpu.processing(ins) != EXCEPTION.NO_FAULT:
            raise ValueError("unsupported instruction at "+hex(pc))
        if check:
            for cell,_ in ins.getLoadAccess()+ins.getStoreAccess():
                addr = cell.getLeaAst()
                if addr is not None:
                    self.fixed(addr)
            return self.get("rip")
        return ins.getSize()

    def equal(self, addr, words, reason):
        differences = [self.a.distinct(self.mem(addr+i),word) for i,word in enumerate(words)]
        if differences:
            self.require(self.a.lnot(self.a.lor(differences)) if len(words)>1 else self.a.lnot(differences[0]),reason)

    def ret(self):
        rsp = self.get("rsp")
        pc = self.fixed(self.mem(rsp,8))
        self.setreg("rsp",rsp+8)
        for name in ("rax","rcx","rdx","rsi","rdi","r8","r9","r10","r11","cf","of","sf","zf","af","pf",
                     *(f"xmm{i}" for i in range(16))):
            self.cpu.symbolizeRegister(getattr(self.r,name))
        return pc


def cursor(raw):
    m = Machine(raw)
    a, cpu, r = m.a,m.cpu,m.r
    offset = a.variable(cpu.symbolizeRegister(r.r14))
    length = a.variable(cpu.symbolizeRegister(r.rbp))
    m.setreg("rbx",32)
    room = a.bv(32,64)-offset
    count = a.ite(a.bvult(length,room),length,room)
    valid = a.bvult(offset,a.bv(32,64))
    pc = 0x21cc3
    while pc<0x21cd3:
        pc += m.step(pc,False)
    m.require(a.lor([a.lnot(valid), cpu.getRegisterAst(r.rdx)==count]), "wrong NSM prefix length")
    m.require(a.lor([a.lnot(valid),(cpu.getRegisterAst(r.zf)==a.bv(1,1))==(length==a.bv(0,64))]), "wrong empty response")
    pc = 0x21cd9
    while pc<0x21cdf:
        pc += m.step(pc,False)
    end = cpu.getRegisterAst(r.r15)
    m.require(a.lor([a.lnot(valid),a.land([end==offset+count,a.bvule(end,a.bv(32,64)),
                                         cpu.getRegisterAst(r.cf)==a.bv(0,1)])]), "invalid NSM cursor")
    m.require(a.lor([a.lnot(valid),(end==a.bv(32,64))==a.bvuge(length,room)]), "wrong completion boundary")


def accepted_first(raw):
    m=Machine(raw)
    base=STACK-8
    m.setreg("rsp",base)
    slot=base+0x100
    tag=m.arbitrary(slot)
    pc=0x16caa
    size=m.step(pc,False)
    branch=pc+size
    if m.raw[branch:branch+6]!=bytes.fromhex("0f85350a0000"):
        raise ValueError("different read refusal branch")
    m.require((m.cpu.getRegisterAst(m.r.zf)==m.a.bv(1,1))==(tag==m.a.bv(1,8)),
              "different read acceptance tag")


def route(raw):
    m = Machine(raw)
    base = STACK-8
    m.setreg("rsp",base)
    pc = 0x14789

    def reach(end):
        nonlocal pc
        for _ in range(100):
            if pc==end:
                return
            pc=m.step(pc)
        raise ValueError("provider route did not reach "+hex(end))

    def returned(target, **registers):
        nonlocal pc
        reach(target)
        pc=m.ret()
        for name,value in registers.items():
            m.setreg(name,value)

    # Enter the measured constructor and its real resolver. Only the hardware
    # open and successful allocation are summarized on this prefix.
    returned(0x21700,rax=73)
    returned(0x1d165)
    reach(0x1d148)
    if (m.get("rdi"),m.get("rsi"))!=(8,4):
        raise ValueError("different RNG allocation")
    returned(0x1d148,rax=RNG)
    reach(0x4f41c)
    if (m.get("r12"),m.get("r13"),m.fixed(m.mem(RNG,4)),m.fixed(m.mem(RNG+4)))!=(RNG,0x9acad8,73,0):
        raise ValueError("different resolved NSM object")
    # Other primitive selections and algorithm checks have succeeded here.
    # Between the first resolver result and this construction arm the saved
    # boxes must survive. Check register writes across all decoded instructions.
    from capstone import Cs, CS_ARCH_X86, CS_MODE_64, CS_GRP_JUMP, CS_GRP_RET
    from capstone.x86 import X86_OP_IMM
    dis=Cs(CS_ARCH_X86,CS_MODE_64)
    dis.detail=True
    code={i.address:i for i in dis.disasm(raw[0x4f3f0:0x4f6f2],0x4f3f0)}
    if sum(i.size for i in code.values())!=0x4f6f2-0x4f3f0:
        raise ValueError("incomplete constructor disassembly")
    edges={}
    for pc,i in code.items():
        dest=[] if i.group(CS_GRP_RET) else [pc+i.size]
        if i.group(CS_GRP_JUMP):
            if i.operands[0].type!=X86_OP_IMM:
                raise ValueError("unresolved constructor jump")
            dest=[i.operands[0].imm]+([] if i.mnemonic=="jmp" else dest)
        edges[pc]={j for j in dest if j in code}
    reached={0x4f41c}
    while True:
        more={n for k in reached if k!=0x4f6ab for n in edges[k]}-reached
        if not more:
            break
        reached.update(more)
    live={0x4f6ab}
    while True:
        more={k for k in reached-live if edges[k]&live}
        if not more:
            break
        live.update(more)
    if 0x4f41c not in live:
        raise ValueError("constructor never installs RNG")
    for addr in live-{0x4f6ab}:
        i=code[addr]
        if any(i.reg_name(reg) in ("r12","r12d","r12w","r12b","r13","r13d","r13w","r13b","rbx","ebx","bx","bl","bh")
               for reg in i.regs_access()[1]):
            raise ValueError("RNG object overwritten at "+hex(i.address))
    pc=0x4f6ab
    reach(0x4f6e2)
    if (m.fixed(m.mem(base+0x228,8)),m.fixed(m.mem(base+0x230,8)))!=(RNG,0x9acad8):
        raise ValueError("different RNG installed in primitives")
    pc=0x147a3
    m.setreg("rsp",base)
    reach(0x1480e)
    if (m.fixed(m.mem(base+0x60,8)),m.fixed(m.mem(base+0x68,8)))!=(RNG,0x9acad8):
        raise ValueError("model worker changed RNG")


def run(raw, chunks, *, static=False, poisoned=False):
    m = Machine(raw)
    frame=STACK-8
    provider=PROVIDER if static else frame+0x20
    output=frame+(0x250 if static else 0x100)
    m.setreg("rsp",frame)
    m.setreg("r15",provider-8)
    m.setreg("r13",frame+0x60)
    m.put(provider,8,RNG)
    m.put(provider+8,8,0x9acad8)
    m.put(output,1,1)  # accepted first-flight read on the responder path
    remote=[m.arbitrary(output+i+1) for i in range(32)]
    m.put(RNG,4,73)
    m.put(RNG+4,1,int(poisoned))
    pc = 0x1b076 if static else 0x16caa
    expected, public, pending = [], [], {}
    ordinal = 0
    scratch = None
    failed = poisoned
    steps = 0
    while pc not in (0x1b096,0x1b164,0x176ed,0x139e0):
        steps += 1
        if steps>15000:
            raise ValueError("draw did not return")
        if pc==0x21c20:
            scratch=m.get("rsi")
            if m.get("rdx")!=32 or m.get("rdi")!=RNG:
                raise ValueError("different RNG consumer")
        if pc==0x22390:
            dst,arg=m.get("rdi"),m.get("rdx")
            if m.get("esi")!=73 or m.fixed(m.mem(arg,8))!=RANDOM or ordinal>=len(chunks):
                raise ValueError("unexpected device request")
            n=chunks[ordinal]
            addr=0x59000000+ordinal*4096
            ordinal+=1
            if n is None:
                # A decoded Error response with no owned allocation.
                m.put(dst,8,0x8000000000000007)
                m.put(dst+8,1,0)
                failed=True
            else:
                cap=n+3
                m.put(dst,8,RANDOM)
                m.put(dst+8,8,cap)
                m.put(dst+16,8,addr)
                m.put(dst+24,8,n)
                words=[m.arbitrary(addr+i) for i in range(cap)]
                expected.extend(words[:min(n,32-len(expected))])
                pending[addr]=cap
                failed |= n==0
            pc=m.ret()
        elif pc==0xa8023:
            dst,src,n=m.get("rdi"),m.get("rsi"),m.get("rdx")
            if src not in pending or n>pending[src] or not scratch<=dst<=scratch+32-n:
                raise ValueError("invalid chunk copy")
            for i in range(n):
                m.assign(dst+i,m.mem(src+i))
            pc=m.ret()
        elif pc==0x1d150:
            addr,n=m.get("rdi"),m.get("rsi")
            if pending.pop(addr,None)!=n or m.get("rdx")!=1:
                raise ValueError("different freed chunk")
            m.equal(addr,[m.a.bv(0,8)]*n,"chunk retained bytes")
            pc=m.ret()
        elif pc==0x4fbd0:
            if failed or not static or m.get("rsi")!=provider:
                raise ValueError("unexpected public key operation")
            m.equal(m.get("rdx"),expected,"static public derivation used different seed")
            public=[m.arbitrary(m.get("rdi")+i) for i in range(32)]
            pc=m.ret()
        else:
            if not any(lo<=pc<hi for lo,hi in [(0x1b076,0x1b096),(0x16caa,0x16d32),
                                                (0x4fd20,0x4fe0f),(0x4f700,0x4f783),(0x21c20,0x21eca),
                                                (0x4ee80,0x4eefd),(0x21680,0x219f0)]):
                raise ValueError("unexpected draw control flow at "+hex(pc))
            pc=m.step(pc)
    if ordinal!=len(chunks) or scratch is None or pending:
        raise ValueError("incomplete draw schedule")
    if m.fixed(m.mem(output))!=int(not failed) or m.fixed(m.mem(RNG+4))!=int(failed):
        raise ValueError("wrong failure state")
    if failed:
        if pc!=(0x1b164 if static else 0x176ed):
            raise ValueError("caller accepted failed draw")
        m.equal(scratch,[m.a.bv(0,8)]*32,"failed draw retained bytes")
    else:
        if len(expected)!=32 or (static and len(public)!=32):
            raise ValueError("incomplete seed")
        m.equal(output+1,expected,"returned seed differs from NSM prefix")
        if not static:
            if pc!=0x139e0 or m.get("rdi")!=provider or m.get("rsi")!=frame+0x60:
                raise ValueError("wrong second flight writer")
            m.equal(m.get("rdx"),expected,"ephemeral writer used different seed")
            m.equal(m.get("rcx"),remote,"ephemeral writer used different peer")
        if static:
            if pc!=0x1b096:
                raise ValueError("static key not accepted")
            m.equal(output+33,public,"different static public key")


def check(path):
    raw=path.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    if digest!=json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    phoff=struct.unpack_from("<Q",raw,32)[0]
    stride,count=struct.unpack_from("<HH",raw,54)
    segments=[struct.unpack_from("<II6Q",raw,phoff+i*stride) for i in range(count)]
    if not any(kind==1 and flags==5 and off==addr and addr<=0x14710 and addr+length>=0x4fe0f
               for kind,flags,off,addr,_,length,_,_ in segments):
        raise ValueError("different code mapping")
    relocs=subprocess.check_output(["readelf","-rW",path],text=True)
    for addr,dest in RELOCS.items():
        if not re.search(rf"^0*{addr:x}\s+\w+\s+R_X86_64_RELATIVE\s+{dest:x}$",relocs,re.M):
            raise ValueError("different provider relocation")
    route(raw)
    accepted_first(raw)
    cursor(raw)
    cases=[[32],[53],[1]*32,[0],[None]]
    for n in range(1,32):
        cases.extend([[n,32-n],[n,43],[n,0],[n,None]])
    for static in (False,True):
        for chunks in cases:
            run(raw,chunks,static=static)
        run(raw,[],static=static,poisoned=True)
    # The previous checks begin at the typed GetRandom return. Verify the
    # driver on all positive lengths used by these runs and CBOR boundaries.
    lengths=sorted({n for parts in cases for n in parts if n is not None} | {255,256,1024,12266})
    wire=[trace(raw,0,bytes(n),random_reply=True) for n in lengths]
    controls=[]
    for name,offset,before,after,trial,reason in [
        ("maximum_instead_of_minimum",0x21cce,0x42,0x47,cursor,"wrong NSM prefix length"),
        ("wrong_ephemeral_seed",0x16d10,0x04,0x0c,
         lambda image:run(image,[32]),"ephemeral writer used different seed"),
        ("reversed_static_halves",0x4f76a,0x4b,0x43,
         lambda image:run(image,[32],static=True),"returned seed differs from NSM prefix")]:
        if raw[offset]!=before:
            raise ValueError("changed control origin at "+hex(offset))
        try:
            trial(raw[:offset]+bytes([after])+raw[offset+1:])
        except ValueError as exc:
            if str(exc)!=reason:
                raise
        else:
            raise ValueError("accepted "+name)
        controls.append(name)
    return {"service_sha256":digest,"checker_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "draw_cases":2*(len(cases)+1),"cursor_offsets":[0,31],"chunk_length_bits":64,
            "device_request_hex":b"\x69GetRandom".hex(),"driver_checker_sha256":hashlib.sha256((HERE/"request_wire.py").read_bytes()).hexdigest(),
            "ioctl":wire[0]["syscall_pc"],"symbolic_bytes_by_return_length":[v["random_bytes"] for v in wire],
            "rejected_changes":controls}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    print(json.dumps(check(parser.parse_args().service),indent=2,sort_keys=True))
