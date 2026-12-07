"""AArch64 subset used by the successful unsigned 48-byte OpenSSL import."""
import ctypes
from dataclasses import dataclass
import re


def disassemble(start, code):
    llvm=ctypes.CDLL("libLLVM.so.19.1")
    for part in ("TargetInfo","TargetMC","Disassembler"):
        getattr(llvm,"LLVMInitializeAArch64"+part)()
    llvm.LLVMCreateDisasm.argtypes=[ctypes.c_char_p,ctypes.c_void_p,ctypes.c_int,ctypes.c_void_p,ctypes.c_void_p]
    llvm.LLVMCreateDisasm.restype=ctypes.c_void_p
    dc=llvm.LLVMCreateDisasm(b"aarch64-linux-gnu",None,0,None,None)
    if not dc:raise ValueError("LLVM AArch64 decoder unavailable")
    decoder=llvm.LLVMDisasmInstruction
    decoder.argtypes=[ctypes.c_void_p,ctypes.c_char_p,ctypes.c_uint64,ctypes.c_uint64,ctypes.c_char_p,ctypes.c_size_t]
    result={}
    buf=ctypes.create_string_buffer(160)
    for i in range(0,len(code),4):
        if decoder(dc,code[i:i+4],4,start+i,buf,len(buf))!=4:raise ValueError("undecodable instruction")
        ins=buf.value.decode().strip().split(None,1)
        args=[] if len(ins)==1 else re.split(r',\s*(?![^\[]*\])',ins[1])
        result[start+i]=(ins[0],args)
    llvm.LLVMDisasmDispose.argtypes=[ctypes.c_void_p]
    llvm.LLVMDisasmDispose(dc)
    return result


def literal(i):return f"#x{i & ((1<<64)-1):016x}"
def term(v):return literal(v) if isinstance(v,int) else v
def signed(n,width):
    n&=(1<<width)-1
    return n-(1<<width) if n>>(width-1) else n


@dataclass(frozen=True)
class Ptr:
    region:str
    offset:int=0


class Terms:
    def __init__(self):
        self.defs=[]
        self.cache={}
        self.goals=[]
        self.assumptions=[]

    def expr(self,text,sort="(_ BitVec 64)"):
        if text not in self.cache:
            key=f"v{len(self.defs)}"
            self.defs.append(f"(define-fun {key} () {sort} {text})")
            self.cache[text]=key
        return self.cache[text]

    def op(self,name,a,b):
        if isinstance(a,Ptr):
            if not isinstance(b,int) or name not in ("bvadd","bvsub"):raise ValueError("non-affine pointer arithmetic")
            delta=signed(b,64)
            return Ptr(a.region,a.offset+(delta if name=="bvadd" else -delta))
        if isinstance(b,Ptr):raise ValueError("unsupported pointer operation")
        ops={"bvadd":int.__add__,"bvsub":int.__sub__,"bvand":int.__and__,"bvor":int.__or__,
             "bvxor":int.__xor__,"bvshl":int.__lshift__,"bvlshr":int.__rshift__}
        if isinstance(a,int) and isinstance(b,int):
            return ops[name](a,b)&((1<<64)-1)
        return self.expr(f"({name} {term(a)} {term(b)})")

    def test(self,condition,a,b,width):
        if isinstance(a,Ptr) or isinstance(b,Ptr):
            if condition!="eq":raise ValueError("unexpected ordering of addresses")
            if a!=b and not (a==0 or b==0):raise ValueError("unexpected inter-region comparison")
            return a==b
        if isinstance(a,int) and isinstance(b,int):
            mask=(1<<width)-1
            a,b=a&mask,b&mask
            return {"eq":a==b,"lo":a<b,"hi":a>b,"lt":signed(a,width)<signed(b,width),
                    "gt":signed(a,width)>signed(b,width)}[condition]
        name={"eq":"=","lo":"bvult","hi":"bvugt","lt":"bvslt","gt":"bvsgt"}[condition]
        def low(v):return f"((_ extract 31 0) {term(v)})" if width==32 else term(v)
        return self.expr(f"({name} {low(a)} {low(b)})","Bool")

    def require(self,p,expected=True):
        if isinstance(p,bool):
            self.goals.append("true" if p==expected else "false")
        else:self.goals.append(p if expected else f"(not {p})")

    def select(self,p,a,b):
        if isinstance(p,bool):return a if p else b
        return self.expr(f"(ite {p} {term(a)} {term(b)})")


class Machine:
    def __init__(self,program,targets,k,mode):
        self.ops=program
        self.targets=targets
        self.k=k
        self.mode=mode
        self.s=Terms()
        self.r={f"x{i}":f"saved{i}" for i in range(31)}
        self.r.update(x0=Ptr("input"),x1=48,x2=0 if mode=="new" else Ptr("bn"),sp=Ptr("stack",96))
        self.mem={}
        self.visited=set()
        self.calls=[]
        self.stores=[]
        self.reads=[]
        self.allocated=mode!="new"
        self.available=mode=="reuse"
        self.cap="capacity" if mode!="new" else 0
        self.original_neg="prior_neg" if mode!="new" else 0
        self.limbs=0 if k==48 else (48-k+7)//8
        if self.allocated:self.object(self.cap,self.original_neg)
        self.s.assumptions.extend(f"(= b{i} #x00)" for i in range(k))
        if k<48:self.s.assumptions.append(f"(distinct b{k} #x00)")
        self.s.assumptions.extend(["(bvule prior_top capacity)","(bvule capacity #x000000007fffffff)","(bvule prior_neg #x0000000000000001)"])
        if self.limbs and mode!="new":
            op="bvuge" if self.available else "bvult"
            self.s.assumptions.append(f"({op} capacity {literal(self.limbs)})")
        self.flags=None

    def object(self,capacity,neg):
        self.mem.update({("bn",0,8):Ptr("limb") if self.available else (Ptr("previous") if self.mode!="new" else 0),("bn",8,4):"prior_top" if self.mode!="new" else 0,
                         ("bn",12,4):capacity,("bn",16,4):neg,("bn",20,4):0})

    def get(self,reg):
        if reg.startswith("#"):return int(reg[1:],0)&((1<<64)-1)
        if reg in ("wzr","xzr"):return 0
        v=self.r[reg.replace("w","x")]
        return self.s.op("bvand",v,0xffffffff) if reg.startswith("w") else v

    def set(self,reg,v):
        if reg in ("wzr","xzr"):return
        if reg.startswith("w"):v=self.s.op("bvand",v,0xffffffff)
        self.r[reg.replace("w","x")]=v

    def addr(self,a,post):
        m=re.fullmatch(r'\[(\w+)(?:, #(-?\d+))?\](!?)',a)
        if not m:raise ValueError("unexpected memory address "+a)
        reg,delta,wb=m.groups()
        p=self.s.op("bvadd",self.get(reg),int(delta or 0))
        if wb:self.set(reg,p)
        if post:self.set(reg,self.s.op("bvadd",self.get(reg),self.get(post[0])))
        return p

    def memory(self,p,n,value=None):
        if not isinstance(p,Ptr):raise ValueError("dereference outside disjoint region")
        region,at=p.region,p.offset
        if region=="input":
            if n!=1 or value is not None or not 0<=at<48:raise ValueError("input bounds")
            self.reads.append(at)
            return self.s.expr(f"((_ zero_extend 56) b{at})")
        if region=="limb":
            if not self.available or n!=8 or at%8 or not 0<=at<8*self.limbs:raise ValueError("limb bounds")
            if value is not None:self.stores.append(at//8)
        elif region=="bn":
            if not self.allocated or (at,n) not in ((0,8),(8,4),(12,4),(16,4),(20,4)):raise ValueError("descriptor bounds")
        elif region=="stack":
            if at<0 or at+n>96 or at%n:raise ValueError("stack bounds")
        else:raise ValueError("unrecognised region")
        key=(region,at,n)
        if value is None:return self.mem[key]
        self.mem[key]=value

    def cond(self,cc):
        a,b,w=self.flags
        if cc=="ne":
            eq=self.s.test("eq",a,b,w)
            return not eq if isinstance(eq,bool) else self.s.expr(f"(not {eq})","Bool")
        return self.s.test(cc,a,b,w)

    def branch(self,p,pc):
        if isinstance(p,bool):return p
        if pc==0x3a6a00: chosen=self.get("x8").offset==self.k
        elif pc==0x3a6a48: chosen=self.mode=="reuse"
        elif pc==0x3a6c18: chosen=True
        else:raise ValueError(f"unexpected symbolic branch at {pc:#x}")
        self.s.require(p,chosen)
        return chosen

    def call(self,target):
        name=self.targets[target];self.calls.append(name)
        if name=="CRYPTO_zalloc":
            if self.mode!="new" or self.allocated or self.get("x0")!=24:raise ValueError("descriptor allocation")
            self.allocated=True
            self.object(0,0)
        elif name=="bn_expand2":
            if self.get("x0")!=Ptr("bn") or self.get("w1")!=self.limbs or self.available:raise ValueError("expansion operands")
            self.available=True
            self.mem["bn",0,8]=Ptr("limb")
            self.mem["bn",12,4]=self.limbs
        else:raise ValueError("unexpected nested call "+name)
        # AAPCS64 caller-saved registers and flags cannot be reused across a helper call.
        for i in range(19):self.r[f"x{i}"]=f"clobber_{len(self.calls)}_{i}"
        self.flags=None
        self.r["x0"]=Ptr("bn")

    def step(self,pc):
        op,args=self.ops[pc]
        g,s=self.get,self.set
        w=lambda r:32 if r.startswith("w") else 64
        if op=="ret":return None
        if op=="nop":return pc+4
        if op in ("b","bl") or op.startswith("b."):
            dest=pc+signed(g(args[0]),64)
            if op=="bl":
                self.r["x30"]=pc+4
                self.call(dest)
            elif op=="b" or self.branch(self.cond(op[2:]),pc):return dest
        elif op in ("cbz","cbnz","tbnz","tbz"):
            value=g(args[0])
            if op in ("tbnz","tbz"):value=self.s.op("bvand",value,1<<g(args[1]))
            zero=self.s.test("eq",value,0,w(args[0]))
            taken=zero
            if op in ("cbnz","tbnz"):
                taken=not zero if isinstance(zero,bool) else self.s.expr(f"(not {zero})","Bool")
            if self.branch(taken,pc):return pc+signed(g(args[-1]),64)
        elif op=="mov":s(args[0],g(args[1]))
        elif op=="adrp":s(args[0],((pc&~0xfff)+signed(g(args[1]),64))&((1<<64)-1))
        elif op in ("ldr","ldrb","str","ldp","stp"):
            count=2 if op in ("ldp","stp") else 1
            p=self.addr(args[count],args[count+1:])
            for reg in args[:count]:
                n=1 if op=="ldrb" else w(reg)//8
                if op.startswith("ld"):s(reg,self.memory(p,n))
                else:self.memory(p,n,g(reg))
                p=self.s.op("bvadd",p,n)
        elif op=="cmp":
            a,b=g(args[0]),g(args[1])
            if args[2:]==["uxtb"]:b=self.s.op("bvand",b,255)
            elif args[2:]:raise ValueError(args)
            self.flags=(a,b,w(args[0]))
        elif op in ("cneg","csel","cinc","cset"):
            cc=self.cond(args[-1])
            if op=="cneg":a,b=self.s.op("bvsub",0,g(args[1])),g(args[1])
            elif op=="csel":a,b=g(args[1]),g(args[2])
            elif op=="cinc":a,b=self.s.op("bvadd",g(args[1]),1),g(args[1])
            else:a,b=1,0
            s(args[0],self.s.select(cc,a,b))
        elif op=="bfi":
            dst,src,shift,count=args
            pos,n=g(shift),g(count)
            mask=((1<<n)-1)<<pos
            kept=self.s.op("bvand",g(dst),~mask & ((1<<64)-1))
            bits=self.s.op("bvand",self.s.op("bvshl",g(src),pos),mask)
            s(dst,self.s.op("bvor",kept,bits))
        elif op in ("add","sub","subs","eor","orr","and","lsr"):
            dest,left,right=args[:3]
            a,b=g(left),g(right)
            if args[3:]==["uxtw"]:b=self.s.op("bvand",b,0xffffffff)
            elif len(args)==4 and args[3].startswith("lsl #"):b=self.s.op("bvshl",b,int(args[3][5:]))
            elif args[3:]:raise ValueError(args)
            if op=="subs":self.flags=(a,b,w(dest))
            names={"add":"bvadd","sub":"bvsub","subs":"bvsub","eor":"bvxor","orr":"bvor","and":"bvand","lsr":"bvlshr"}
            s(dest,self.s.op(names[op],a,b))
        else:raise ValueError(f"unsupported {op} at {pc:#x}")
        return pc+4

    def run(self):
        pc=0x3a690c
        for _ in range(1800):
            self.visited.add(pc)
            pc=self.step(pc)
            if pc is None:break
        else:raise ValueError("unexpected nontermination")
        if self.get("x0")!=Ptr("bn") or self.get("sp")!=Ptr("stack",96):raise ValueError("return state")
        if any(self.get(f"x{i}")!=f"saved{i}" for i in range(19,31)):raise ValueError("callee-saved register")
        if self.stores!=list(range(self.limbs)):raise ValueError("limb write footprint")
        if self.reads!=list(range(min(self.k+1,48)))+list(range(47,self.k-1,-1)):raise ValueError("input read footprint")
        expected_calls=(["CRYPTO_zalloc"] if self.mode=="new" else [])+(["bn_expand2"] if self.limbs and self.mode!="reuse" else [])
        if self.calls!=expected_calls:raise ValueError("helper schedule")
        S=self.s
        word=lambda name: self.mem["bn",name,4]
        S.require(S.test("lo",word(12),self.limbs,32),False)
        S.require(S.test("eq",word(8),self.limbs,32))
        S.require(S.test("eq",word(16),0 if self.limbs else self.original_neg,32))
        # Compare the zero-padded numerical magnitude to the independent BE
        # definition, not just to a rearrangement of the addresses visited.
        output=[term(self.mem["limb",8*i,8]) if i<self.limbs else literal(0) for i in reversed(range(6))]
        concat=lambda parts:parts[0] if len(parts)==1 else f"(concat {parts[0]} {concat(parts[1:])})"
        S.goals.append(f"(= {concat(output)} {concat([f'b{i}' for i in range(48)])})")
        if self.limbs:S.goals.append(f"(distinct {output[6-self.limbs]} {literal(0)})")
        # Declared variables are independent. All original callee-saved values
        # were checked by reference above; successful execution did not consume
        # a helper-clobbered register before defining it.
        declarations=[f"(declare-const b{i} (_ BitVec 8))" for i in range(48)]
        declarations+=["(declare-const prior_top (_ BitVec 64))","(declare-const capacity (_ BitVec 64))","(declare-const prior_neg (_ BitVec 64))"]
        return "\n".join(["(push)",*declarations,*S.defs,*[f"(assert {p})" for p in S.assumptions],
                          "(check-sat)",f"(assert (not (and {' '.join(S.goals)})))","(check-sat)","(pop)"])
