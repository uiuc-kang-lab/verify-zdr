"""Check architectural paths and byte coverage of the measured V3 inner codecs."""
import argparse
import hashlib
from pathlib import Path
import re

from check_embedding import SERVICE
from check_rounds import FAMILIES, width
from check_sqrt import disassemble, output

PRIVATE = object()
MASK = 2**64-1


def trace(code, start, decoder):
    regs = {"rdi":("source",0),"rsp":("stack",0)}
    regs["rsi" if decoder else "rdx"] = ("output",0)
    events = []
    saved = []
    flags = PRIVATE
    def get(x):
        if x.startswith("$"):
            return int(x[1:],0)
        return regs.get(FAMILIES[x[1:]],PRIVATE)
    def put(x,v):
        # Track public pointers only at full width. Conservatively forget a
        # register after a partial write, even if only its low byte varies.
        if width(x)<4 or (width(x)<8 and isinstance(v,tuple)):
            v=PRIVATE
        elif width(x)==4 and isinstance(v,int):
            v &= 0xffffffff
        regs[FAMILIES[x[1:]]]=v
    def address(x):
        m = re.fullmatch(r"(-?0x[0-9a-f]+)?\((%\w+)(?:,(%\w+),(\d+))?\)",x)
        if not m:
            raise ValueError("unrecognized address "+x)
        disp,base,index,scale=m.groups()
        off=int(disp or "0",0)
        if index:
            i=get(index)
            if not isinstance(i,int):
                raise ValueError("private index")
            off += i*int(scale)
        v=get(base)
        if isinstance(v,tuple):
            return (v[0],v[1]+off)
        if isinstance(v,int):
            return (v+off)&MASK
        return PRIVATE
    def access(x,n,kind):
        a=address(x)
        if not isinstance(a,tuple):
            raise ValueError("unknown effective address")
        if a[0]!="stack":
            events.append((kind,n,*a))
    pc=start
    for steps in range(10000):
        nxt,asm=code[pc]
        op,*tail=asm.split(maxsplit=1)
        args=tail[0].split(" <",1)[0] if tail else ""
        p=re.split(r",(?![^()]*\))",args)
        dst=p[-1]
        if op=="push":
            saved.append(args)
            regs["rsp"]=("stack",regs["rsp"][1]-8)
        elif op=="pop":
            if args!=saved.pop():
                raise ValueError("wrong pop")
            put(args,PRIVATE)
            regs["rsp"]=("stack",regs["rsp"][1]+8)
        elif op=="ret":
            if saved or regs["rsp"]!=("stack",0):
                raise ValueError("wrong stack at return")
            return steps+1,events
        elif op=="jne":
            if flags is PRIVATE:
                raise ValueError("private branch")
            if not flags:
                nxt=int(args,16)
        elif op=="lea":
            put(dst,address(p[0]))
        elif op in ("mov","movl","movzbl"):
            n=4 if op=="movl" else next(width(x) for x in p if x.startswith("%"))
            if "(" in p[0]:
                access(p[0],n,"read")
                v=PRIVATE
            else:
                v=get(p[0])
            if "(" in dst:
                access(dst,n,"write")
            else:
                put(dst,v)
        elif op in ("cmp","test","inc","setb","sete","xor","or","and","bswap","neg","sbb"):
            n=next(width(x) for x in reversed(p) if x.startswith("%"))
            for x in p:
                if "(" in x:
                    access(x,n,"read")
            if op=="cmp":
                a,b=map(get,p)
                flags=(a==b) if isinstance(a,int) and isinstance(b,int) else PRIVATE
            elif op=="test":
                flags=PRIVATE
            else:
                v=PRIVATE
                if op=="xor" and p[0]==dst:
                    v=0
                if op=="inc" and isinstance(get(dst),int):
                    v=(get(dst)+1)&MASK
                put(dst,v)
                if op not in ("setb","sete","bswap"):
                    flags=PRIVATE
        elif op!="nopl":
            raise ValueError("unclassified instruction "+asm)
        pc=nxt
    raise ValueError("codec instruction limit exceeded")


def evaluator(path):
    # Compare the caller through ordinary return, including its frame layout.
    # Each line below is one basic block ending at a helper call or return.
    blocks = [
        ("push %rbp|push %r15|push %r14|push %r13|push %r12|push %rbx|sub $0x448,%rsp|"
         "mov %r9,0x10(%rsp)|mov %r8,0x18(%rsp)|mov %rcx,%r14|mov %rdx,%r12|mov %rsi,%r13|"
         "mov %rdi,%rbx|lea 0x34(%rsp),%rbp|lea 0x91f57(%rip),%r15|mov $0x414,%edx|"
         "mov %rbp,%rdi|xor %esi,%esi|call *%r15"),
        "mov %r14,%rdi|mov %rbp,%rsi|call *0x5b7aa4(%rip)",
        ("mov %edx,%r14d|lea 0x24(%rsp),%rdi|mov %rbx,%rsi|mov %rbp,%rdx|mov %rax,%rcx|"
         "mov %r13,%r8|mov %r12,%r9|call *0x5b80af(%rip)"),
        "mov $0x414,%edx|mov %rbp,%rdi|xor %esi,%esi|call *%r15",
        ("mov 0x10(%rsp),%rax|mov (%rax),%rax|mov (%rax),%eax|mov %eax,0x8(%rsp)|"
         "movl $0x2000,0xc(%rsp)|lea 0x8(%rsp),%rdi|mov $0x1,%esi|xor %edx,%edx|"
         "call *0x5b78fa(%rip)"),
        ("test %eax,%eax|sets %al|movzwl 0xe(%rsp),%ecx|test $0x2038,%ecx|setne %bl|"
         "or %al,%bl|mov %ebx,%eax|xor $0x1,%al|and %r14b,%al|movzbl %al,%esi|"
         "lea 0x24(%rsp),%rdi|mov 0x18(%rsp),%rdx|call *0x5b78f3(%rip)"),
        "mov %ebx,%eax|add $0x448,%rsp|pop %rbx|pop %r12|pop %r13|pop %r14|pop %r15|pop %rbp|ret",
    ]
    start,end,code=disassemble(path,"7v3_wire8evaluateNCNvCsdUTkie3h6CB_13nitro_service3runs_0EBX_",kind_expected="t")
    pc=start
    for block in blocks:
        for expected in block.split("|"):
            pc,asm=code[pc]
            if " ".join(asm.split("#")[0].split())!=expected:
                raise ValueError("different evaluator operation "+asm)
    if pc!=end:
        raise ValueError("extra evaluator instructions")
    relocs=output("readelf","-Wr",path)
    for slot,target in (("5c9990","48ac0"),("5c9fb8","4a070"),("5c9838","a0eea"),("5c9860","48a70")):
        if not re.search(rf"^0*{slot}\s+\S+\s+R_X86_64_RELATIVE\s+{target}$",relocs,re.M):
            raise ValueError("different evaluator helper")
    if "# a3e2a <memset>" not in code[0x11ecc][1]:
        raise ValueError("wrong wipe target")
    print(f"{len(code)} evaluator instructions, six fixed call sites, one zero-timeout poll")


def check(path):
    if hashlib.sha256(path.read_bytes()).hexdigest()!=SERVICE:
        raise ValueError("wrong measured service")
    evaluator(path)
    check_codecs(path)


def check_codecs(path):
    for decoder,name in ((True,"14decode_request"),(False,"12encode_reply")):
        start,_,code=disassemble(path,"7v3_wire"+name)
        steps,events=trace(code,start,decoder)
        if decoder:
            expected=[("read",4,"source",0),("read",4,"source",4)]
            for i in range(261):
                expected.extend([("read",4,"source",8+4*i),("write",4,"output",4*i)])
        else:
            expected=[("read",1,"source",12),("write",4,"output",0)]
            for i,j in ((8,4),(0,8),(4,12)):
                expected.extend([("read",4,"source",i),("write",4,"output",j)])
        if events!=expected:
            raise ValueError("codec buffer access mismatch")
        print(f"{name}: {steps} instructions, {len(events)} non-stack data accesses")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    check(cli.parse_args().service)
