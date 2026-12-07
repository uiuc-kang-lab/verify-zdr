"""Bounded ARM64 execution for the selected division path. All addresses are public.

A concolic branch is accepted only when its symbolic guard is proved for the
entire stated input class. Concrete witnesses merely select a candidate path.
"""
from dataclasses import dataclass
import subprocess


def lit(x, n):
    return f"(_ bv{x % (1 << n)} {n})"


@dataclass(frozen=True)
class Value:
    value: int
    size: int
    symbol: str | None = None

    def term(self):
        return self.symbol or lit(self.value, self.size)


def constant(v, n=64):
    return Value(v % (1 << n), n)


class Machine:
    def __init__(self, code):
        self.code = code
        self.reg = {}
        self.mem = {}
        self.flags = {}
        self.defs = []
        self.guards = []
        self.touched = set()
        self.readonly = []
        self.writable = []

    def node(self, sample, size, expr, deps):
        if all(d.symbol is None for d in deps):
            return constant(sample, size)
        var = f"t{len(self.defs)}"
        self.defs.append(f"(define-fun {var} () (_ BitVec {size}) {expr})")
        return Value(sample % (1 << size), size, var)

    def crop(self, a, n, offset=0):
        if n == a.size and offset == 0:
            return a
        if n > a.size:
            assert offset == 0
            expr = f"((_ zero_extend {n-a.size}) {a.term()})"
        else:
            expr = f"((_ extract {offset+n-1} {offset}) {a.term()})"
        return self.node(a.value >> offset, n, expr, (a,))

    def join(self, hi, lo):
        return self.node((hi.value << lo.size) | lo.value, hi.size + lo.size,
                         f"(concat {hi.term()} {lo.term()})", (hi,lo))

    def op(self, name, a, b):
        assert a.size == b.size
        x,y,n = a.value,b.value,a.size
        functions = {"add":lambda:x+y, "sub":lambda:x-y, "mul":lambda:x*y,
                     "and":lambda:x&y, "orr":lambda:x|y, "eor":lambda:x^y,
                     "lsl":lambda:x<<y, "lsr":lambda:x>>y,
                     "asr":lambda:((x ^ (1<<(n-1))) - (1<<(n-1))) >> y,
                     "udiv":lambda:x//y}
        code = {"lsl":"shl","lsr":"lshr","asr":"ashr","orr":"or","eor":"xor"}.get(name,name)
        return self.node(functions[name](), n, f"(bv{code} {a.term()} {b.term()})", (a,b))

    def comp(self, name,a,b):
        assert a.size == b.size
        x,y,n = a.value,b.value,a.size
        signed = lambda v: (v ^ (1<<(n-1))) - (1<<(n-1))
        predicates = {"eq":x==y, "lo":x<y, "hi":x>y, "lt":signed(x)<signed(y),
                      "gt":signed(x)>signed(y)}
        smt = {"eq":"=", "lo":"bvult","hi":"bvugt","lt":"bvslt","gt":"bvsgt"}[name]
        return self.node(int(predicates[name]),1,f"(ite ({smt} {a.term()} {b.term()}) #b1 #b0)",(a,b))

    def choose(self, g,a,b):
        assert g.size == 1 and a.size == b.size
        if g.symbol is None:
            return a if g.value else b
        return self.node((a if g.value else b).value, a.size,
                         f"(ite (= {g.term()} #b1) {a.term()} {b.term()})",(g,a,b))

    def read(self, name):
        size = 32 if name.startswith("w") else 64
        if name in ("wzr","xzr"):
            return constant(0,size)
        return self.crop(self.reg[name.replace("w","x",1) if name.startswith("w") else name],size)

    def put(self,name,value):
        if name not in ("xzr","wzr"):
            size = 32 if name.startswith("w") else 64
            self.reg[name.replace("w","x",1) if name.startswith("w") else name] = self.crop(self.crop(value,size),64)

    def set(self, name, num):
        self.put(name, constant(num))

    def operand(self, text,n):
        if text.startswith("#"):
            return constant(int(text[1:],0),n)
        return self.crop(self.read(text),n)

    def shift(self,a,kind,by):
        by=self.op("and",self.crop(by,a.size),constant(a.size-1,a.size))
        return self.op(kind,a,by)

    def arg(self, items,n):
        a = self.operand(items[0],n)
        if len(items)==1:
            return a
        kind,_,count = items[1].partition(" ")
        if kind=="sxtw":
            a=self.signed_word(a)
            kind="lsl"
        return self.shift(a,kind,self.operand(count,n))

    def signed_word(self,a):
        b=self.crop(a,32)
        return self.node((b.value ^ (1<<31))-(1<<31),64,f"((_ sign_extend 32) {b.term()})",(b,))

    def addr(self, t):
        assert t.symbol is None
        return t.value

    def load(self,p,n):
        if n==32:
            return self.mem[p]
        return self.join(self.load(p+n//16,n//2),self.load(p,n//2))

    def store(self,p,v):
        if v.size==32:
            self.mem[p]=v
        else:
            h=v.size//2
            self.store(p,self.crop(v,h))
            self.store(p+h//8,self.crop(v,h,h))

    def compare(self,a,b):
        self.flags = {k:self.comp(k,a,b) for k in ("eq","lo","hi","lt","gt")}
        self.flags["hs"]=self.op("eor",self.flags["lo"],constant(1,1))

    def adding(self,a,b,carry):
        n=a.size
        wide=self.op("add",self.op("add",self.crop(a,n+1),self.crop(b,n+1)),self.crop(carry,n+1))
        result=self.crop(wide,n)
        # Only C is consumed after ADDS/ADCS/CMN on this path. A missing flag fails closed.
        self.flags={"hs":self.crop(wide,1,n)}
        return result

    def cond(self,k):
        if k in self.flags:
            return self.flags[k]
        inverse={"ne":"eq","ls":"hi","ge":"lt","le":"gt","lo":"hs","pl":"mi","vc":"vs"}
        return self.op("eor",self.flags[inverse[k]],constant(1,1))

    def branch(self,g):
        if g.symbol is not None:
            self.guards.append(f"(= {g.term()} {lit(g.value,1)})")
        return bool(g.value)

    def memory(self, ins, operands):
        pre,tail=operands.split("[",1)
        body,post=tail.split("]",1)
        names=pre.strip(", ").split(", ")
        addr=body.split(", ")
        base=addr[0]
        p=self.addr(self.read(base))
        if len(addr)>1:
            p=(p+self.addr(self.arg(addr[1:],64))) % (1<<64)
        if post=="!":
            self.set(base,p)
        for name in names:
            n=32 if name.startswith("w") else 128 if name.startswith("q") else 64
            if ins in ("ldp","ldr","ldur","ldrsw"):
                v=self.load(p,n if ins!="ldrsw" else 32)
                if name.startswith("q"):
                    self.reg[name]=v
                else:
                    self.put(name,self.signed_word(v) if ins=="ldrsw" else v)
            else:
                if any(a <= p < b for a,b in self.readonly):
                    raise ValueError("write into read-only operand")
                if self.writable and not any(lo<=p and p+n//8<=hi for lo,hi in self.writable):
                    raise ValueError("store outside allocated regions")
                self.store(p,self.reg[name] if name.startswith("q") else self.read(name))
            p+=n//8
        if post and post!="!":
            self.set(base, self.addr(self.read(base))+int(post.strip(", ")[1:],0))

    def step(self, pc, hook):
        ins, text=self.code[pc]
        self.touched.add(pc)
        a=text.split(", ")
        if ins in ("ldr","ldp","ldur","ldrsw","str","stur","stp"):
            self.memory(ins,text)
            return pc+4
        if ins=="b" or ins.startswith("b.") or ins in ("cbz","cbnz"):
            dst=int(a[-1][1:],0)
            if ins in ("cbz","cbnz"):
                arg=self.read(a[0]); g=self.comp("eq",arg,constant(0,arg.size))
                take=self.branch(g)==(ins=="cbz")
            else:
                take=ins=="b" or self.branch(self.cond(ins[2:]))
            return dst if take else pc+4
        if ins in ("tbz","tbnz"):
            bit=self.crop(self.read(a[0]),1,int(a[1][1:],0))
            taken=self.branch(bit)==(ins=="tbnz")
            return int(a[2][1:],0) if taken else pc+4
        if ins=="bl":
            dst=int(a[0][1:],0)
            self.set("x30",pc+4)
            if hook(self,dst):
                return pc+4
            return dst
        if ins=="ret":
            return self.addr(self.read("x30"))
        if ins=="mrs":
            assert a[1]=="nzcv"
            # Only C is live across MRS/MSR here. The saved architectural C bit is 29.
            self.put(a[0],self.shift(self.crop(self.cond("hs"),64),"lsl",constant(29)))
            return pc+4
        if ins=="msr":
            assert a[0]=="nzcv"
            self.flags={"hs":self.crop(self.read(a[1]),1,29)}
            return pc+4
        if ins=="dup":
            assert a[0].endswith(".2d")
            b=self.read(a[1]); self.reg["q"+a[0][1:].split(".")[0]]=self.join(b,b)
            return pc+4
        if ins=="and" and a[0].startswith("v"):
            assert all(t.endswith(".16b") for t in a)
            d,b,c=["q"+t[1:].split(".")[0] for t in a]
            self.reg[d]=self.op("and",self.reg[b],self.reg[c])
            return pc+4
        n=32 if a[0].startswith("w") else 64
        def v(i):
            return self.operand(a[i],n)
        if ins=="cmp":
            self.compare(v(0),self.arg(a[1:],n))
            return pc+4
        if ins=="ccmp":
            assert a[2]=="#0" and a[3]=="eq"
            previous=self.cond("eq")
            left,right=v(0),v(1)
            self.compare(left,right)
            self.flags["mi"]=self.crop(self.op("sub",left,right),1,n-1)
            self.flags["vs"]=self.op("eor",self.flags["mi"],self.flags["lt"])
            # A failed predicate installs immediate NZCV=0000. Thus C=0 makes
            # HI false and LO true; N=Z=V=0 makes signed GT true.
            fallback={"eq":0,"lo":1,"hi":0,"lt":0,"gt":1,"hs":0,"mi":0,"vs":0}
            self.flags={k:self.choose(previous,self.flags[k],constant(bit,1)) for k,bit in fallback.items()}
            return pc+4
        if ins=="cmn":
            self.adding(v(0),v(1),constant(0,1))
            return pc+4
        if ins in ("mov","sxtw"):
            r=v(1) if ins=="mov" else self.signed_word(v(1))
        elif ins in ("add","sub","mul","and","orr","eor","udiv"):
            r=self.op(ins,v(1),self.arg(a[2:],n))
        elif ins in ("lsr","lsl","asr"):
            r=self.shift(v(1),ins,v(2))
        elif ins=="umulh":
            r=self.crop(self.op("mul",self.crop(v(1),128),self.crop(v(2),128)),64,64)
        elif ins=="msub":
            r=self.op("sub",v(3),self.op("mul",v(1),v(2)))
        elif ins=="extr":
            r=self.crop(self.join(v(1),v(2)),n,int(a[3][1:],0))
        elif ins in ("subs","negs"):
            left,right=(v(1),v(2)) if ins=="subs" else (constant(0,n),v(1))
            self.compare(left,right)
            if ins=="negs":
                self.flags["mi"]=self.comp("lt",self.op("sub",left,right),constant(0,n))
            r=self.op("sub",left,right)
        elif ins in ("adds","adc","adcs"):
            saved=self.flags.copy()
            r=self.adding(v(1),v(2),constant(0,1) if ins=="adds" else self.cond("hs"))
            if ins=="adc":
                self.flags=saved
        elif ins=="neg":
            r=self.op("sub",constant(0,n),v(1))
        elif ins in ("csel","csneg"):
            alt=v(2)
            if ins=="csneg":
                alt=self.op("sub",constant(0,n),alt)
            r=self.choose(self.cond(a[3]),v(1),alt)
        elif ins in ("cset","csetm"):
            r=self.choose(self.cond(a[1]),constant(1 if ins=="cset" else -1,n),constant(0,n))
        elif ins=="cinc":
            r=self.op("add",v(1),self.crop(self.cond(a[2]),n))
        elif ins=="sbfiz":
            assert a[2:]==["#3","#0x20"]
            r=self.shift(self.signed_word(v(1)),"lsl",constant(3))
        else:
            raise ValueError(f"unsupported instruction at {pc:#x}: {ins} {text}")
        self.put(a[0],r)
        return pc+4

    def run(self, pc,end,hook=lambda m,d:False):
        for _ in range(1600):
            if pc==end:
                return
            pc=self.step(pc,hook)
        raise ValueError("bounded path did not terminate")

    def prove(self, solver, decls, premise, goal, *, expected="unsat"):
        checks=[*self.guards,goal]
        query="\n".join(["(set-logic QF_BV)",decls,*self.defs,
                          f"(assert {premise})","(assert (not (and "+" ".join(checks)+")))",
                          "(check-sat)"])
        r=subprocess.run([solver,"-in"],input=query,text=True,capture_output=True,timeout=75,check=True)
        if r.stdout.strip()!=expected or r.stderr:
            raise ValueError(f"expected {expected}, found {r.stdout!r} {r.stderr!r}")
