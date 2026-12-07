"""Execute public x86 RMSNorm control while abstracting private arithmetic."""
import argparse
from collections import Counter
import hashlib
from pathlib import Path
import re
import struct

from check_wipe import block
from compare_stack_wipe import rodata

from check_embedding import SERVICE
from check_rounds import FAMILIES
from check_sqrt import check as check_sqrt, disassemble, output

PRIVATE = object()
MASK = 2**64 - 1


def value_blocks(path, code):
    normalized = {pc: (end, " ".join(asm.split("#")[0].split(" <")[0].split()))
                  for pc, (end, asm) in code.items()}
    base, data = rodata(path)
    # Consecutive operations are separate binary32 roundings. The unrolled
    # accumulator changes register but consumes each square in input order.
    block(normalized, 0x48e44, "xorps %xmm0,%xmm0")
    block(normalized, 0x48e50, """movss (%r15,%rcx,4),%xmm1
movss 0x4(%r15,%rcx,4),%xmm2
mulss %xmm1,%xmm1
addss %xmm1,%xmm0
mulss %xmm2,%xmm2
addss %xmm0,%xmm2
movss 0x8(%r15,%rcx,4),%xmm1
mulss %xmm1,%xmm1
addss %xmm2,%xmm1
movss 0xc(%r15,%rcx,4),%xmm0
mulss %xmm0,%xmm0
addss %xmm1,%xmm0""")
    block(normalized, 0x48eb5, """xorps %xmm1,%xmm1
cvtsi2ss %r14d,%xmm1
divss %xmm1,%xmm0
addss 0x45e613(%rip),%xmm0
call *0x580469(%rip)
movss 0x45e5d1(%rip),%xmm1
divss %xmm0,%xmm1""")
    for pc, displacement, value in ((0x48ec1, 0x45e613, 1e-6), (0x48ecf, 0x45e5d1, 1.0)):
        offset = normalized[pc][0] + displacement - base
        if offset < 0 or data[offset:offset+4] != struct.pack("<f", value):
            raise ValueError("different RMS normalization constant")
    block(normalized, 0x48fbf, """movzbl 0x1(%rcx,%rdi,1),%eax
shl $0x18,%eax
movzbl (%rcx,%rdi,1),%r8d
shl $0x10,%r8d
or %eax,%r8d
movd %r8d,%xmm0
movss (%r15,%rdi,2),%xmm2
mulss %xmm1,%xmm2
mulss %xmm0,%xmm2
movss %xmm2,(%r12,%rdi,2)""")


def run(code, pc, width):
    regs = dict(rdi=("input",0),rsi=width,rdx=("descriptor",0),rcx=("output",0),r8=width)
    descriptor = {0:2, 8:("weights",0), 16:2*width}
    saved = []
    accesses = []
    flags = None
    calls = []
    visits = Counter()
    def get(s):
        if s.startswith("$"):
            return int(s[1:],0)
        name = FAMILIES[s[1:]]
        v = regs.get(name,PRIVATE)
        if s[1:] == name or v is PRIVATE:
            return v
        if not isinstance(v,int):
            raise ValueError("truncated pointer")
        return v & 0xffffffff  # only 32-bit aliases occur on this path
    def put(s,v):
        name = FAMILIES[s[1:]]
        if s[1:] != name and v is not PRIVATE:
            if not isinstance(v,int):
                raise ValueError("partial pointer write")
            v &= 0xffffffff
        regs[name] = v
    def address(s):
        m = re.fullmatch(r"(0x[\da-f]+)?\((%\w+)(?:,(%\w+),([1248]))?\)",s)
        if not m:
            raise ValueError("unexpected memory operand " + s)
        disp,base,index,scale = m.groups()
        offset = int(disp or "0",0)
        if index:
            val = get(index)
            if not isinstance(val,int):
                raise ValueError("private or noninteger index")
            offset += val*int(scale)
        if base == "%rip":
            return ("text",nxt+offset)
        val = get(base)
        if isinstance(val,tuple):
            return (val[0],val[1]+offset)
        if isinstance(val,int):
            return (val+offset)&MASK
        raise ValueError("private base")
    for steps in range(40000):
        visits[pc] += 1
        nxt,asm = code[pc]
        asm = asm.split("#",1)[0].strip()
        op,*tail = asm.split(maxsplit=1)
        args = tail[0] if tail else ""
        p = re.split(r",(?![^()]*\))",args)
        if op in ("je","jne","jae"):
            if flags is None:
                raise ValueError("private branch")
            a,b = flags
            if {"je":a==b,"jne":a!=b,"jae":a>=b}[op]:
                nxt = int(args.split()[0],16)
        elif op == "jmp":
            nxt = int(args.split()[0],16)
        elif op == "push":
            saved.append((args,get(args)))
        elif op == "pop":
            reg,v = saved.pop()
            if args!=reg:
                raise ValueError("unbalanced frame")
            put(args,v)
        elif op == "ret":
            if saved or calls != [0x48ec9]:
                raise ValueError("incomplete normalization")
            # Ignore fixed code constants and stack traffic when checking the
            # expected tensor schedule. Those addresses were checked separately.
            expected = [("read",4,("input",4*i)) for i in range(width)]
            for i in range(width):
                expected.extend([("read",1,("weights",2*i+1)), ("read",1,("weights",2*i)),
                                 ("read",4,("input",4*i)), ("write",4,("output",4*i))])
            if accesses != expected:
                raise ValueError("unexpected tensor access")
            for entry, count in ((0x48e44,1), (0x48e50,width//4), (0x48ea0,0),
                                 (0x48eb5,1), (0x48ecf,1), (0x48fbf,width)):
                if visits[entry] != count:
                    raise ValueError("different normalization value path")
            return steps+1
        elif op in ("mov","movabs","movzbl"):
            if "(" in p[0]:
                where = address(p[0])
                if where[0]=="descriptor":
                    v=descriptor[where[1]]
                else:
                    if op != "movzbl":
                        raise ValueError("unexpected integer tensor load")
                    accesses.append(("read",1,where))
                    v=PRIVATE
            else:
                v=get(p[0])
            put(p[1],v)
        elif op == "lea":
            put(p[1],address(p[0]))
        elif op in ("cmp","test"):
            a,b=get(p[1]),get(p[0])
            if not isinstance(a,int) or not isinstance(b,int):
                flags=None
            else:
                flags=(a,b) if op=="cmp" else (a & b,0)
        elif op in ("add","and","or","xor","shl"):
            zero = op=="xor" and p[0]==p[1]
            a,b = (0,0) if zero else (get(p[1]),get(p[0]))
            if zero:
                v=0
            elif isinstance(a,int) and isinstance(b,int):
                v={"add":lambda:a+b,"and":lambda:a&b,"or":lambda:a|b,
                   "xor":lambda:a^b,"shl":lambda:a<<b}[op]() & MASK
            else:
                v=PRIVATE
            put(p[1],v)
            flags=None
        elif op in ("movss","mulss","addss","divss","xorps","cvtsi2ss","movd"):
            if pc == 0x48eb8 and get("%r14d") != width:
                raise ValueError("different mean-square denominator")
            for operand in p:
                if "(" in operand:
                    where = address(operand)
                    if where[0]!="text":
                        direction = "write" if operand == p[-1] else "read"
                        accesses.append((direction,4,where))
            if not (p[-1].startswith("%xmm") or (op=="movss" and "(" in p[-1])):
                raise ValueError("private arithmetic escaped to scalar state")
        elif op=="call" and pc==0x48ec9 and args=="*0x580469(%rip)":
            calls.append(pc)
            for reg in ("rax","rcx","rdx","rsi","rdi","r8","r9","r10","r11"):
                regs[reg]=PRIVATE
            flags=None
        elif op not in ("nopl","nopw","nop"):
            raise ValueError("unclassified instruction " + asm)
        pc=nxt
    raise ValueError("instruction limit exceeded")


def check(path):
    if hashlib.sha256(path.read_bytes()).hexdigest()!=SERVICE:
        raise ValueError("wrong service identity")
    if not re.search(r"^0*5c9338\s+\S+\s+R_X86_64_RELATIVE\s+49db0$",output("readelf","-Wr",path),re.M):
        raise ValueError("different square-root relocation")
    sqrt = check_sqrt(path)
    start,_,code=disassemble(path,"11transformer4norm",kind_expected="t")
    value_blocks(path, code)
    for width in (128,1024):
        count=run(code,start,width)+sqrt["retired_instructions"]
        print(f"width {width}: {count} instructions including sqrt")


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    check(cli.parse_args().service)
