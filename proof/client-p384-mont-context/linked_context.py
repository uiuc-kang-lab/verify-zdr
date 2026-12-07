"""Execute fixed public Montgomery constructors on the original AArch64 instruction bytes."""
from bisect import bisect_right
from collections import Counter
from pathlib import Path
import hashlib
import struct
import sys

import capstone
from neon import emulate
from triton import ARCH,EXCEPTION,MODE,Instruction,MemoryAccess,TritonContext,SOLVER_STATE

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"client-p384-remainder"))
from proof import CLIENT,N,P,selected,integration

B=1<<64
R=1<<384
STACK=0x7000000
HALT=0x8800000


class Image:
    def __init__(self,elf):
        self.decoder=capstone.Cs(capstone.CS_ARCH_ARM64,capstone.CS_MODE_ARM)
        self.data,_,_=selected(elf)
        self.symbols,_=integration.native.elf.machine.symbols(self.data)
        self.by_name={r["symbol"]:r for r in self.symbols}
        self.by_pc={}
        for row in self.symbols:
            if row["size"]>0:
                self.by_pc.setdefault(row["address"],[]).append(row)
        self.starts=sorted(self.by_pc)
        self.segments=[]
        phoff=struct.unpack_from("<Q",self.data,32)[0]
        stride,count=struct.unpack_from("<HH",self.data,54)
        for i in range(count):
            kind,flags,offset,address,_,filesz,memsz,_=struct.unpack_from("<II6Q",self.data,phoff+i*stride)
            if kind==1:self.segments.append((address,address+memsz,flags,self.data[offset:offset+filesz]))
        self.program={}
        self.text={}
        self.names={}

    def entry(self,name):
        return self.by_name[name]["address"]

    def instruction(self,pc):
        if pc not in self.program:
            idx=bisect_right(self.starts,pc)-1
            if idx<0:raise ValueError(f"outside linked text: {pc:#x}")
            candidates=self.by_pc[self.starts[idx]]
            r=max(candidates,key=lambda r:r["size"])
            a,n=r["address"],r["size"]
            if not a<=pc<a+n:raise ValueError(f"outside symbol extent: {pc:#x}")
            raw=integration.native.elf._linked_data(self.data,a,n,5)
            for j in range(0,n,4):
                self.program[a+j]=raw[j:j+4];self.names[a+j]=r["symbol"]
            self.text[r["symbol"]]=[hex(a),n,hashlib.sha256(raw).hexdigest()]
        return self.program[pc]


class Run:
    def __init__(self,image):
        self.image=image
        self.t=TritonContext(ARCH.AARCH64)
        self.t.setMode(MODE.AST_OPTIMIZATIONS,True);self.t.setMode(MODE.CONSTANT_FOLDING,True)
        # Instructions are fetched from the separately authenticated executable segment.
        # Only initialized bytes of each load segment may be used as literal data.
        self.literal=[]
        for lo,hi,_,data in image.segments:
            self.t.setConcreteMemoryAreaValue(lo,data);self.literal.append((lo,lo+len(data)))
        self.blocks={}
        self.defined=set()
        self.heap=0x9000000
        self.ctx=None
        self.visits=Counter();self.helpers=Counter();self.aliases=Counter()
        self.hooks={}
        self.last=0
        self.steps=0
        self.runs=[]
        self.alloc_calls=("CRYPTO_malloc","CRYPTO_zalloc","CRYPTO_free","CRYPTO_clear_free","memcpy",
                          "memmove","memset")
        self.functions={image.entry(n):n for n in self.alloc_calls}
        self.at={}
        self.mutations={}

    def put(self,r,v):
        reg=getattr(self.t.registers,r);self.t.concretizeRegister(reg);self.t.setConcreteRegisterValue(reg,v)

    def exact(self,node,value):
        if node.isSymbolized():
            if self.t.getModel(node!=value,status=True,timeout=10000)[1]!=SOLVER_STATE.UNSAT:
                raise ValueError(f"unconstrained operand at {self.last:#x}")
        return value

    def get(self,r):
        name=getattr(self.t.registers,r)
        ast=self.t.getRegisterAst(name);v=self.t.getConcreteRegisterValue(name)
        self.exact(ast,v)
        if ast.isSymbolized():self.put(r,v)
        return v

    def alloc_range(self,a,n,write=False):
        if n==0:return
        if not (STACK-0x10000<=a and a+n<=STACK or any(b<=a and a+n<=b+s for b,s in self.blocks.items())
                or not write and any(b<=a and a+n<=e for b,e in self.literal)):
            raise ValueError(f"outside {'write' if write else 'read'} {a:#x}+{n} at {self.last:#x}")
        if not write and not any(b<=a and a+n<=e for b,e in self.literal) and not all(i in self.defined for i in range(a,a+n)):
            raise ValueError(f"uninitialized read {a:#x}+{n} at {self.last:#x}")

    def raw(self,a,n):
        self.alloc_range(a,n)
        for i in range(a,a+n):
            byte=MemoryAccess(i,1)
            if self.t.isMemorySymbolized(byte):
                self.exact(self.t.getMemoryAst(byte),self.t.getConcreteMemoryValue(byte))
        return self.t.getConcreteMemoryAreaValue(a,n)

    def write(self,a,b):
        self.alloc_range(a,len(b),True)
        if b:self.t.setConcreteMemoryAreaValue(a,b)
        self.defined.update(range(a,a+len(b)))

    def load(self,a,n=8):return int.from_bytes(self.raw(a,n),"little")
    def store(self,a,v,n=8):self.write(a,v.to_bytes(n,"little"))

    def allocate(self,n,zero):
        if not 0<n<=0x10000:raise ValueError(f"allocation size {n}")
        a=self.heap;self.heap+=(n+63)&~31;self.blocks[a]=n
        if zero:self.write(a,bytes(n))
        return a

    def deallocate(self,a):
        if a:
            n=self.blocks.pop(a,None)
            if n is None:raise ValueError("invalid release")
            self.defined.difference_update(range(a,a+n))

    def bn(self,v,flags=0):
        obj=self.allocate(24,True);top=(v.bit_length()+63)//64
        if top:
            a=self.allocate(top*8,False);self.write(a,v.to_bytes(top*8,"little"));self.store(obj,a)
        self.store(obj+8,top,4);self.store(obj+12,top,4);self.store(obj+20,flags,4)
        return obj

    def number(self,obj):
        top=self.load(obj+8,4);cap=self.load(obj+12,4);neg=self.load(obj+16,4)
        if not (top<=cap<=256 and neg in (0,1)):raise ValueError("invalid BIGNUM")
        value=self.load(self.load(obj),8*top) if top else 0
        return -value if neg else value

    def skip(self,value,ret):
        # The materialized C operations may destroy volatile GPRs, SIMD registers
        # and flags. Prove caller does not require them at any subsequent use.
        for r in [*(f"x{i}" for i in range(19)),*(f"v{i}" for i in (*range(8),*range(16,32))),
                  "x30","n","z","c","v"]:
            self.t.symbolizeRegister(getattr(self.t.registers,r))
        ast=self.t.getAstContext()
        for i in range(8,16):
            reg=getattr(self.t.registers,f"q{i}")
            low=ast.extract(63,0,self.t.getRegisterAst(reg))
            high=ast.variable(self.t.newSymbolicVariable(64))
            self.t.assignSymbolicExpressionToRegister(self.t.newSymbolicExpression(ast.concat([high,low])),reg)
        if value is not None:self.put("x0",value)
        self.put("pc",ret)

    def provider(self,name):
        args=lambda n:[self.get(f"x{i}") for i in range(n)]
        if name=="CRYPTO_zalloc" or name=="CRYPTO_malloc":
            return self.allocate(self.get("x0"),name=="CRYPTO_zalloc")
        if name in ("CRYPTO_free","CRYPTO_clear_free"):
            self.deallocate(self.get("x0"));return None
        if name in ("memcpy","memmove"):
            dst,src,n=args(3);self.write(dst,self.raw(src,n));return dst
        if name=="memset":
            dst,byte,n=args(3);self.write(dst,bytes([byte&255])*n);return dst
        raise ValueError(f"unknown helper {name}")

    def step(self,pc):
        self.last=pc
        if pc==self.image.entry("bn_mul_mont") and self.get("x5")==6:
            dst,a,b,modulus,nptr=[self.get(f"x{i}") for i in range(5)]
            mod=self.load(modulus,48);left=self.load(a,48);right=self.load(b,48)
            if mod not in (P,N) or left>=mod or right>=mod or self.load(nptr)!=(-pow(mod,-1,B))%B:
                raise ValueError("unmet six-word Montgomery precondition")
            ranges=[(dst,48),(a,48),(b,48),(modulus,48),(nptr,8)]
            if any(p%8 for p,n in ranges):raise ValueError("unaligned external word operand")
            for j,(p,n) in enumerate(ranges):
                for k,(q,t) in enumerate(ranges[:j]):
                    if not (p+n<=q or q+t<=p or j<3 and k<3 and p==q):
                        raise ValueError("unexpected multiply operand overlap")
            self.write(dst,(left*right*pow(R,-1,mod)%mod).to_bytes(48,"little"))
            self.helpers["verified_six_word_bn_mul_mont"]+=1
            self.skip(1,self.get("x30"));return
        if pc==self.image.entry("bn_div_words") and self.get("x2")==B-1 and self.get("x0")<B-1:
            # Universal fixed-divisor contract for these very linked bytes,
            # including the original software half-word passes and preserved ABI.
            h,j=self.get("x0"),self.get("x1")
            self.helpers["verified_bn_div_words_M64"]+=1
            self.skip(h+int(h+j>=B-1),self.get("x30"));return
        if pc in self.at:self.at[pc](self)
        if pc in self.functions or pc in self.hooks:
            ret=self.get("x30")
            if pc in self.hooks:
                name,fn=self.hooks[pc];out=fn(self)
            else:
                name=self.functions[pc];out=self.provider(name)
            self.helpers[name]+=1;self.skip(out,ret);return
        raw=self.image.instruction(pc)
        ins=Instruction(pc,self.mutations.get(pc,raw))
        op=int.from_bytes(ins.getOpcode(),"little")
        # AddWithCarry has a mathematical carry bit even when Rm+borrow
        # overflows a word. Model all four register variants uniformly.
        if op&0xffffffe0 in (0xd53b4200,0xd51b4200):
            if not emulate(self,pc,ins.getOpcode()):raise ValueError("unsupported NZCV access")
        elif op&0x1fe0fc00==0x1a000000:
            width=64 if op>>31 else 32
            mask=(1<<width)-1
            negative=bool(op&(1<<30))
            flags=bool(op&(1<<29))
            def arg(index):
                return 0 if index==31 else self.get(f"x{index}")&mask
            left=arg((op>>5)&31)
            right=arg((op>>16)&31)
            rhs=right^mask if negative else right
            total=left+rhs+self.get("c")
            result=total&mask
            if (op&31)!=31:self.put(f"x{op&31}",result)
            if flags:
                sign=1<<(width-1)
                for name,bit in (("n",bool(result&sign)),("z",result==0),("c",total>mask),
                                 ("v",bool(~(left^rhs)&(left^result)&sign))):
                    self.put(name,int(bit))
            self.put("pc",pc+4)
            self.aliases["AddWithCarry"]+=1
        elif self.t.processing(ins)!=EXCEPTION.NO_FAULT:
            # Triton 1.0rc4 leaves the SUBS-from-WZR alias undecoded.
            op=int.from_bytes(ins.getOpcode(),"little")
            if op&0xffe0ffe0==0x6b0003e0:  # SUBS Wd,WZR,Wm
                src=(op>>16)&31;dst=op&31
                value=self.get(f"x{src}")&0xffffffff if src!=31 else 0
                result=(-value)&0xffffffff
                if dst!=31:self.put(f"x{dst}",result)
                for flag,bit in [("n",result>>31),("z",result==0),("c",value==0),("v",value==1<<31)]:
                    self.put(flag,int(bit))
                self.put("pc",pc+4);self.aliases["SUBS Wd,WZR,Wm"]+=1
            elif op&0xfffffc00==0x937d7c00:  # SBFIZ Xd,Xn,#3,#32
                src=(op>>5)&31;dst=op&31
                x=self.get(f"x{src}")&0xffffffff if src!=31 else 0
                val=((x^(1<<31))-(1<<31))*8
                if dst!=31:self.put(f"x{dst}",val%(1<<64))
                self.put("pc",pc+4);self.aliases["SBFIZ Xd,Xn,#3,#32"]+=1
            elif not emulate(self,pc,ins.getOpcode()):raise ValueError(f"unsupported instruction {pc:#x}: {ins}")
        for access,_ in ins.getLoadAccess():
            self.exact(access.getLeaAst(),access.getAddress())
            self.alloc_range(access.getAddress(),access.getSize())
        for access,_ in ins.getStoreAccess():
            self.exact(access.getLeaAst(),access.getAddress())
            a,n=access.getAddress(),access.getSize()
            self.alloc_range(a,n,True);self.defined.update(range(a,a+n))
        self.steps+=1;self.visits[self.image.names[pc]]+=1

    def call(self,name,*args,returns=True):
        initial=self.steps
        for i in range(31):
            self.t.symbolizeRegister(getattr(self.t.registers,f"x{i}"))
        for name_ in ("n","z","c","v",*(f"v{i}" for i in range(32))):
            self.t.symbolizeRegister(getattr(self.t.registers,name_))
        ast=self.t.getAstContext()
        vectors={i:ast.extract(63,0,self.t.getRegisterAst(getattr(self.t.registers,f"v{i}"))) for i in range(8,16)}
        preserved={i:self.t.getRegisterAst(getattr(self.t.registers,f"x{i}")) for i in range(19,30)}
        self.put("sp",STACK);self.put("x30",HALT)
        for i,v in enumerate(args):self.put(f"x{i}",v)
        self.put("pc",self.image.entry(name))
        while (pc:=self.get("pc"))!=HALT:
            if self.steps-initial>300000:raise ValueError("native step bound")
            self.step(pc)
        if self.get("sp")!=STACK:raise ValueError("unbalanced native return")
        ast=self.t.getAstContext()
        facts=[self.t.getRegisterAst(getattr(self.t.registers,f"x{i}"))==node for i,node in preserved.items()]
        facts.extend(ast.extract(63,0,self.t.getRegisterAst(getattr(self.t.registers,f"v{i}")))==node for i,node in vectors.items())
        if self.t.getModel(ast.lnot(ast.land(facts)),status=True,timeout=15000)[1]!=SOLVER_STATE.UNSAT:
            raise ValueError("callee-preserved registers were not restored")
        self.runs.append((name,self.steps-initial))
        # Stack lifetime ends on complete return. Subsequent calls must initialize their stack.
        self.defined.difference_update(range(STACK-0x10000,STACK))
        return self.get("x0") if returns else None


def record(run,c):
    return dict(ri=run.load(c+88,4),modulus=run.number(c+24),modulus_top=run.load(c+32,4),
                modulus_sign=run.load(c+40,4),rr=run.number(c),rr_top=run.load(c+8,4),
                rr_sign=run.load(c+16,4),n0=run.load(c+72),n0_high=run.load(c+80))


def expected(mod):
    return dict(ri=384,modulus=mod,modulus_top=6,modulus_sign=0,rr=R*R%mod,rr_top=6,
                rr_sign=0,n0=(-pow(mod,-1,B))%B,n0_high=0)
