"""Lift the measured request sanitizer and token selection to bitvectors."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess

from check_embedding import SERVICE
from check_rounds import FAMILIES, width
from check_sqrt import disassemble, output


def bv(x,n):
    return f"(_ bv{x % (1<<n)} {n})"


def resize(x,a,b):
    if a==b:
        return x
    if a<b:
        return f"((_ zero_extend {b-a}) {x})"
    return f"((_ extract {b-1} 0) {x})"


class Lift:
    def __init__(self):
        self.lines=["(set-logic QF_BV)"]
        self.state={}
        self.checks=[]
        self.flags=None
        self.overflow=None
        self.sign=None
        self.index=0

    def var(self,name,n=64):
        self.lines.append(f"(declare-const {name} (_ BitVec {n}))")
        return name

    def read(self,k,n):
        if k.startswith("$"):
            return bv(int(k[1:],0),n)
        key=FAMILIES[k[1:]] if k.startswith("%") else k
        if key not in self.state:
            self.state[key]=self.var(f"u{self.index}")
            self.index+=1
        return resize(self.state[key],64,n)

    def write(self,k,x,n):
        if k.startswith("%") and n<32:
            x=f"(concat ((_ extract 63 {n}) {self.read(k,64)}) {x})"
        else:
            x=resize(x,n,64)
        key=FAMILIES[k[1:]] if k.startswith("%") else k
        name=f"t{self.index}"
        self.index+=1
        self.lines.append(f"(define-fun {name} () (_ BitVec 64) {x})")
        self.state[key]=name

    def block(self,code,start,end):
        pc=start
        while pc!=end:
            nxt,asm=code[pc]
            op,args=asm.split(maxsplit=1)
            p=re.split(r",(?![^()]*\))",args.split(" <",1)[0])
            dst=p[-1]
            if op=="lea":
                m=re.fullmatch(r"(-?0x[0-9a-f]+)\((%[a-z0-9]+)\)",p[0])
                n=8*width(dst)
                x=f"(bvadd {self.read(m[2],n)} {bv(int(m[1],0),n)})"
            else:
                n=next(8*width(i) for i in reversed(p) if i.startswith("%"))
                b=self.read(dst,n)
                a=self.read(p[0],n)
                if op in ("cmp","test"):
                    self.overflow=None
                    self.sign=f"(bvslt (bvand {a} {b}) {bv(0,n)})" if op=="test" else None
                    self.flags=(f"(= {b} {a})",f"(bvult {b} {a})") if op=="cmp" else (f"(= (bvand {a} {b}) {bv(0,n)})","false")
                    pc=nxt
                    continue
                if op=="sets":
                    if self.sign is None: raise ValueError("undefined sign flag")
                    x=f"(ite {self.sign} #x01 #x00)"
                elif op=="seto":
                    if self.overflow is None: raise ValueError("undefined overflow flag")
                    x=f"(ite {self.overflow} #x01 #x00)"
                elif op in ("setb","sete","setne"):
                    eq,cf=self.flags
                    cond={"setb":cf,"sete":eq,"setne":f"(not {eq})"}[op]
                    x=f"(ite {cond} #x01 #x00)"
                elif op in ("sbb","adc"):
                    operation="bvsub" if op=="sbb" else "bvadd"
                    x=f"({operation} ({operation} {b} {a}) (ite {self.flags[1]} {bv(1,n)} {bv(0,n)}))"
                    self.flags=None
                elif op=="mov":
                    x=a
                elif op in ("movzbl","movzwl"):
                    source_width=8 if op=="movzbl" else 16
                    x=resize(self.read(p[0],source_width),source_width,32)
                elif op=="bswap" and n==32:
                    pieces=[f"((_ extract {i+7} {i}) {a})" for i in (0,8,16,24)]
                    x=f"(concat {pieces[0]} (concat {pieces[1]} (concat {pieces[2]} {pieces[3]})))"
                elif op in ("inc","sar"):
                    x=f"(bvadd {b} {bv(1,n)})" if op=="inc" else f"(bvashr {b} {a})"
                    self.flags=None
                elif op in ("and","xor","or","neg","not"):
                    x=f"(bv{op} {a})" if op in ("neg","not") else f"(bv{op} {b} {a})"
                    if op!="not": self.flags=None
                else:
                    raise ValueError(asm)
            if op=="neg": self.overflow=f"(= {a} {bv(1<<(n-1),n)})"
            elif op not in ("mov","lea","sets","seto","sete","setne","setb","not","movzwl","movzbl","bswap"):
                self.overflow=None
                self.sign=None
            if op=="neg": self.sign=None
            self.write(dst,x,n)
            pc=nxt


def checked(path,z3):
    if hashlib.sha256(path.read_bytes()).hexdigest()!=SERVICE:
        raise ValueError("different service")
    _,_,decode=disassemble(path,"7v3_wire14decode_request")
    _,_,gen=disassemble(path,"9v3_decode8generate")
    _,_,step=disassemble(path,"7decoderNtB4_7Decoder4step")
    m=Lift()
    limit=bv(151936,32)
    def network_word(x):
        parts=[f"((_ extract {i+7} {i}) {x})" for i in (0,8,16,24)]
        return f"(concat {parts[0]} (concat {parts[1]} (concat {parts[2]} {parts[3]})))"
    header=m.read("(%rdi)",32)
    encoded_count=m.read("0x4(%rdi)",32)
    m.block(decode,0x48ac6,0x48af9)
    count=m.read("%eax",32)
    m.checks.extend([f"(= {count} {network_word(encoded_count)})",
                     f"(= {m.read('%r9',64)} {bv(0,64)})",f"(= {m.read('%r8b',8)} #x01)"])
    length_ok=f"(and (bvuge {count} {bv(1,32)}) (bvule {count} {bv(261,32)}))"
    i=m.var("slot_index")
    prefix=m.var("prefix_valid",1)
    m.write("%r9",i,64)
    m.write("%r8b",resize(prefix,1,8),8)
    raw_word=m.read("0x8(%rdi,%r9,4)",32)
    ident=network_word(raw_word)
    m.block(decode,0x48b00,0x48b42)
    raw=m.read("(%rsi,%r9,4)",32)
    in_vocab=f"(bvult {ident} {limit})"
    current_ok=f"(and (= {prefix} #b1) {in_vocab} (or (bvult {i} {resize(count,32,64)}) (= {ident} {bv(0,32)})))"
    m.checks.extend([f"(= {raw} (ite {in_vocab} {ident} {bv(0,32)}))",
                     f"(= {m.read('%r8b',8)} (ite {current_ok} #x01 #x00))",f"(bvult {raw} {limit})"])
    if [" ".join(decode[pc][1].split(" <")[0].split()) for pc in (0x48b42,0x48b45,0x48b4c)] != [
            "inc %r9","cmp $0x105,%r9","jne 48b00"]:
        raise ValueError("different admission loop")
    m.block(decode,0x48b4e,0x48b70)
    safe=m.read("%rax",64)
    accept=f"(and (= {network_word(header)} #x56335131) {length_ok} {current_ok})"
    m.checks.extend([f"(= {safe} (ite {length_ok} {resize(count,32,64)} {bv(1,64)}))",
                     f"(= {m.read('%dl',8)} (ite {accept} #x01 #x00))"])
    # The emitted vocabulary scan starts best=0. Any group iteration takes
    # either the old best or its own bounded public index, for arbitrary keys.
    m.state={}
    prev=m.read("%ebx",32)
    idx=m.read("%ecx",32)
    m.block(gen,0x4a2a4,0x4a2cc)
    best=m.read("%ebx",32)
    m.checks.append(f"(=> (and (bvult {prev} {limit}) (bvult {idx} {limit})) (bvult {best} {limit}))")
    # At the outer loop join, update the saved first token by conditional mask.
    m.state={}
    first=m.read("0x50(%rsp)",32)
    prediction=m.read("%ebx",32)
    m.block(gen,0x4a123,0x4a144)
    saved=m.read("%edi",32)
    m.checks.append(f"(=> (and (bvult {first} {limit}) (bvult {prediction} {limit})) (bvult {saved} {limit}))")
    m.state={}
    m.write("%rdi",saved,32)
    m.write("%esi",raw,32)
    round_id=m.read("%rbp",64)
    used=m.read("0x10(%rsp)",64)
    active=m.read("%r8b",1)
    m.block(gen,0x4a197,0x4a1e5)
    token=m.read("%rsi",64)
    m.checks.append(f"(=> (bvult {saved} {limit}) (bvule {token} {bv(151935,64)}))")
    feedback=f"(and (= {round_id} {used}) (= {active} #b1) (distinct {saved} {bv(151643,32)}) (distinct {saved} {bv(151645,32)}))"
    expected=f"(ite (bvult {round_id} {used}) {raw} (ite {feedback} {saved} {bv(0,32)}))"
    m.checks.append(f"(= {token} {resize(expected,32,64)})")
    for pc,line in {0x4a10d:"xor %edi,%edi",0x4a181:"mov $0x0,%esi",
                    0x4a194:"mov (%rax,%rbp,4),%esi",0x4a1f0:"call *0x57f8d2(%rip)",
                    0x4a248:"xor %ebx,%ebx",0x4a24a:"mov $0x1,%ecx",
                    0x4a2cc:"inc %rcx",0x4a2cf:"cmp %rcx,%r15",0x4a2d2:"jne 4a250"}.items():
        if " ".join(gen[pc][1].split("#")[0].split(" <")[0].split())!=line:
            raise ValueError("different native token induction boundary")
    guards={0x46573:"cmp $0x2517f,%rsi",0x4657a:"ja 48283",0x46582:"cmp $0x25180,%rcx",
            0x465a0:"cmp 0x60(%rdi),%rcx",0x46610:"cmp $0x128c0000,%rax",
            0x46654:"mov $0x400,%ecx",0x46661:"call *0x582e81(%rip)"}
    for pc,line in guards.items():
        if " ".join(step[pc][1].split("#")[0].split(" <")[0].split())!=line:
            raise ValueError("changed step guard or dispatch")
    # Trace the public BF16 case from the function entry to the scan call.
    # RSI carries the private ID throughout. Its sole read is the guarded
    # comparison discharged above. Only the tag dispatch jumps on this path.
    pc=min(step)
    while pc!=0x46661:
        nxt,asm=step[pc]
        op=asm.split()[0]
        if re.search(r"%(?:rsi|esi|si|sil)\b",asm) and pc!=0x46573:
            raise ValueError("unexpected token use before scan")
        if op.startswith("j"):
            if pc not in (0x4657a,0x46589,0x465a4,0x465b8,0x465be,0x46616):
                raise ValueError("unexpected step-entry branch")
            if pc==0x465be:
                nxt=int(asm.split()[1],16)
        elif op not in ("push","sub","mov","cmp","test","lea"):
            raise ValueError("unexpected step-entry instruction")
        pc=nxt
    relocs=output("readelf","-Wr",path)
    for slot,target in (("5c9990","48ac0"),("5c9fb8","4a070"),("5c9ac8","46560"),("5c94e8","48b80")):
        if not re.search(rf"^0*{slot}\s+\S+\s+R_X86_64_RELATIVE\s+{target}$",relocs,re.M):
            raise ValueError("different call relocation")
    script="\n".join(m.lines+["(check-sat)",f"(assert (not (and {' '.join(m.checks)})))","(check-sat)"])
    p=subprocess.run([z3,"-in"],input=script,text=True,capture_output=True)
    if p.returncode or p.stdout.splitlines()!=["sat","unsat"]:
        raise ValueError("native token induction failed: "+p.stdout[:300])
    print("native request sanitization, prediction and feedback preserve the step admission bound")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    cli.add_argument("z3",type=Path)
    args=cli.parse_args()
    checked(args.service,args.z3)
