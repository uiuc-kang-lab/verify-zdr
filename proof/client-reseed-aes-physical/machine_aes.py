"""Byte-level semantics of reached SIMD instructions; scalar/control/address path uses Triton."""
import re
from capstone import Cs, CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN
from execution import Run, require
from native import cell, put, registers
from fips import schedule, encrypt
from certificate import Audit

EXPAND, ECB = 0x3f09a0, 0x3f0d00
LITERALS = 0x2f2440
DECODER = Cs(CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN)


class VectorRun:
    def __init__(self, raw, entry, audit):
        self.run = Run(raw, entry, 16)
        self.s = self.run.s
        self.a = audit
        self.scalar_accesses = []
        original_step = self.s.step
        def checked_step(pc, allowed):
            inst = original_step(pc, allowed)
            for write, accesses in ((False, inst.getLoadAccess()), (True, inst.getStoreAccess())):
                for memory, _ in accesses:
                    address, size = memory.getAddress(), memory.getSize()
                    if self.run.stack.evaluate() <= address and address+size <= self.run.sp.evaluate():
                        continue
                    expected = self.guard.get((address, size, write))
                    require(expected is not None, "unaccounted scalar access to vector data")
                    self.s.add("scalar schedule field", memory.getLeaAst(), expected)
                    self.scalar_accesses.append((size,write))
            return inst
        self.s.step = checked_step
        self.mem = {}
        self.v = {}
        self.records = []
        self.writes = []
        self.guard = {}

    def new(self, label, at, n, write=True):
        return self.run.object(label, at, n, write)

    def source(self, ptr, data):
        self.mem.update((ptr.evaluate()+i, v) for i, v in enumerate(data))

    def rd(self, expr, size, write=False):
        address = expr.evaluate()
        regions = [r for r in self.s.regions if r.witness <= address and address+size <= r.witness+r.size]
        if not write and LITERALS <= address and address+size <= LITERALS+32:
            self.s.add("fixed key-schedule constants", expr, address)
            return [self.a.literal(k) for k in self.s.static(address,size,4)]
        require(len(regions)==1 and (not write or regions[0].writable), "vector outside owned region")
        reg=regions[0]
        self.s.add("owned vector address "+reg.name,expr,reg.pointer+address-reg.witness)
        if write:
            self.writes.append((reg.name,address-reg.witness,size))
        else:
            require(all(address+j in self.mem for j in range(size)), "uninitialized vector read")
            return [self.mem[address+j] for j in range(size)]

    def vector(self, ins):
        op, args = ins.mnemonic, ins.op_str
        regs = [int(v) for v in re.findall(r"\bv([0-9]+)\.",args)]
        if op in ("ld1","st1"):
            m = re.fullmatch(r"\{(v\d+\.(?:16b|4s)(?:, v\d+\.(?:16b|4s))*)\}, \[(x\d+)\](?:, (#[0-9a-fx]+|x\d+))?",args)
            require(m is not None,"unsupported SIMD memory operand "+args)
            base=self.s.word(m[2]);n=16*len(regs)
            if op=="ld1":
                require(all(j not in range(8,16) for j in regs),"callee-saved SIMD register modified")
                data=self.rd(base,n)
                for j,r in enumerate(regs):self.v[r]=data[16*j:16*(j+1)]
            else:
                self.rd(base,n,True)
                self.source(base,sum((self.v[r] for r in regs),[]))
            if m[3]:
                advance=int(m[3][1:],0) if m[3][0]=="#" else self.s.word(m[3])
                put(self.s,m[2],base+advance)
            return True
        if not regs:return False
        shapes = {"eor":r"v\d+\.16b, v\d+\.16b, v\d+\.16b",
                  "aese":r"v\d+\.16b, v\d+\.16b", "aesmc":r"v\d+\.16b, v\d+\.16b",
                  "ext":r"v\d+\.16b, v\d+\.16b, v\d+\.16b, #(?:0x[0-9a-f]+|[0-9]+)",
                  "tbl":r"v\d+\.16b, \{v\d+\.16b\}, v\d+\.16b",
                  "shl":r"v\d+\.16b, v\d+\.16b, #1"}
        if op in shapes:require(re.fullmatch(shapes[op],args) is not None,"SIMD encoding width or argument shape")
        a=self.a
        d=regs[0]
        require(d not in range(8,16),"callee-saved SIMD register modified")
        if op=="eor":
            if regs[1]==regs[2]:v=[a.literal(0)]*16
            else:v=[a.add(x,y) for x,y in zip(self.v[regs[1]],self.v[regs[2]])]
        elif op=="mov":
            require(re.fullmatch(r"v\d+\.16b, v\d+\.16b",args),"SIMD move shape")
            v=self.v[regs[1]]
        elif op=="aese":
            state=[a.add(x,y) for x,y in zip(self.v[d],self.v[regs[1]])]
            # ARM ShiftRows followed by per-byte substitution.
            order=(0,5,10,15,4,9,14,3,8,13,2,7,12,1,6,11)
            v=[a.sub(state[k]) for k in order]
        elif op=="aesmc":
            v=[]
            for col in range(4):
                b=self.v[regs[1]][col*4:col*4+4]
                parity=a.add(*b)
                v.extend(a.add(u,parity,a.times2(a.add(u,b[(j+1)%4]))) for j,u in enumerate(b))
        elif op=="ext":
            shift=int(args.split("#")[-1],0)
            v=(self.v[regs[1]]+self.v[regs[2]])[shift:shift+16]
        elif op=="tbl":
            require(len(regs)==3 and args.count("{")==1,"SIMD lookup shape")
            require(all(not t[1] for t in self.v[regs[2]]),"symbolic lookup positions")
            v=[self.v[regs[1]][i] if i<16 else a.literal(0) for i,_ in self.v[regs[2]]]
        elif op=="dup":
            require(re.fullmatch(r"v\d+\.4s, v\d+\.s\[3\]",args),"duplicate word shape")
            v=self.v[regs[1]][12:16]*4
        elif op=="shl":
            require(args.endswith(".16b, #1") and all(not t[1] for t in self.v[regs[1]]),"Rcon shift shape")
            v=[a.literal((x<<1)&255) for x,_ in self.v[regs[1]]]
        else:raise ValueError("unsupported vector instruction "+str(ins))
        require(len(v)==16,"incomplete vector")
        self.v[d]=v
        return True

    def execute(self):
        s=self.s
        for _ in range(1200):
            pc=s.word("pc").evaluate()
            if pc==self.run.lr.evaluate():break
            [inst]=DECODER.disasm(s.static(pc,4,5),pc)
            if self.vector(inst):
                s.add("SIMD instruction address",s.word("pc"),pc)
                s.steps.append(pc);put(s,"pc",pc+4)
            else:
                self.run.step(pc)
        registers(s,pc=self.run.lr,sp=self.run.sp,**self.run.saved)
        s.discharged()


def expand(raw,audit):
    v=VectorRun(raw,EXPAND,audit);s,a=v.s,v.a
    key=v.new("raw key",0x51002000,32,False);out=v.new("expanded key",0x51004000,244)
    data=[a.variable(("key",i)) for i in range(32)]
    v.guard[(out.evaluate()+240,4,True)] = out+240
    v.source(key,data)
    for r,x in (("x0",key),("x1",256),("x2",out)):put(s,r,x)
    v.execute()
    registers(s,x0=0);s.add("AES-256 round count",cell(s,out+240,4),14)
    require(v.rd(out,240)==schedule(a,data),"native round-key schedule differs from FIPS 197")
    require(v.scalar_accesses==[(4,True)],"different schedule round-count write")
    require(v.writes==[("expanded key",16*i,16) for i in range(15)],"different round key stores")
    s.discharged()
    return dict(instructions=len(s.steps),solver_claims=len(s.claims),stored_round_keys=15,rounds=14)


def blocks(raw,n,alias,audit):
    v=VectorRun(raw,ECB,audit);s,a=v.s,v.a
    inp=v.new("input blocks",0x51002000,n,alias)
    out=inp if alias else v.new("output blocks",0x51004000,n)
    keys=v.new("round-key table",0x51006000,244,False)
    k=[a.variable(("schedule",i)) for i in range(240)]
    data=[a.variable(("input",i)) for i in range(n)]
    v.guard[(keys.evaluate()+240,4,False)] = keys+240
    v.source(inp,data);v.source(keys,k);v.run.init(keys+240,s.bv(14,32))
    for reg,val in (("x0",inp),("x1",out),("x2",n),("x3",keys),("x4",1)):put(s,reg,val)
    v.execute()
    want=sum((encrypt(a,k,data[i:i+16]) for i in range(0,n,16)),[])
    require(v.rd(out,n)==want,"native encrypted blocks differ from FIPS 197")
    require(v.scalar_accesses==[(4,False)],"different schedule round-count read")
    label="input blocks" if alias else "output blocks"
    require(v.writes==[(label,i,16) for i in range(0,n,16)],"different ECB output stores")
    s.discharged()
    return dict(instructions=len(s.steps),solver_claims=len(s.claims),blocks=n//16,in_place=alias,actual_output_bytes=n)
