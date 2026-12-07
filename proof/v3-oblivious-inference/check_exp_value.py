"""Check the measured exponential's numerical path against v3_math::exp."""
import argparse
import hashlib
from pathlib import Path
import re
import struct
import subprocess
import sys

from canonical_candidate_profile import PUBLIC_LIFETIME, SUPERVISED_IMAGES, check_supervised_service
from check_exp import check as check_trace
from check_cache import instructions
from check_stack_wipe import SERVICE
from check_embedding import SERVICE as ORIGINAL_SERVICE
from check_rounds import FAMILIES, width
from check_token import Lift, bv, resize
from check_wipe import block
from compare_stack_wipe import rodata


def bits(x):
    return int.from_bytes(struct.pack("<f",x),"little")


def word(x):
    return bv(x,32)


def verify(machine,z3,label):
    script = "\n".join(machine.lines + ["(check-sat)",
        f"(assert (not (and {' '.join(machine.checks)})))","(check-sat)"])
    result = subprocess.run([z3,"-in"],input=script,text=True,capture_output=True,check=True)
    if result.stdout.splitlines() != ["sat","unsat"]:
        raise ValueError(f"{label} failed: {result.stdout}")


def integer_path(code,start,end,m,base,data):
    """Interpret public-address low-word operations, including partial GPR writes."""
    flags = {}
    pc = start
    while pc != end:
        nxt,asm = code[pc]
        op,args = asm.split(maxsplit=1)
        operands = args.split(",")
        src,dst = operands[0],operands[-1]
        def key(x):
            return x[1:] if x.startswith("%xmm") else x
        def read(x,n):
            if x.endswith("(%rip)"):
                offset = nxt+int(x.split("(")[0],16)-base
                if not 0 <= offset <= len(data)-4: raise ValueError("invalid constant")
                return word(struct.unpack_from("<I",data,offset)[0])
            return m.read(key(x),n)
        n = next((width(x)*8 for x in reversed(operands)
                  if x.startswith("%") and not x.startswith("%xmm")),32)
        if op in ("mov","movd","movss"): value = read(src,n)
        elif op=="lea" and src=="-0x4(%rsp)": value = f"(bvsub {m.read('%rsp',64)} {bv(4,64)})"
        elif op=="movzbl": value = resize(read(src,8),8,32)
        elif op=="ucomiss":
            a,b = (f"((_ to_fp 8 24) {read(x,32)})" for x in (dst,src))
            unordered = f"(or (fp.isNaN {a}) (fp.isNaN {b}))"
            flags = {"a":f"(fp.gt {a} {b})","be":f"(or {unordered} (fp.leq {a} {b}))","p":unordered}
            pc=nxt
            continue
        elif op in ("cmp","sub"):
            a,b = read(dst,n),read(src,n)
            flags = {"ae":f"(bvuge {a} {b})","g":f"(bvsgt {a} {b})",
                     "ge":f"(bvsge {a} {b})","l":f"(bvslt {a} {b})","b":f"(bvult {a} {b})"}
            if op=="cmp":
                pc=nxt
                continue
            value = f"(bvsub {a} {b})"
        elif op.startswith("set"):
            value = f"(ite {flags[op[3:]]} #x01 #x00)"
        elif op.startswith("cmov"):
            value = f"(ite {flags[op[4:]]} {read(src,n)} {read(dst,n)})"
        elif op=="sbb" and src==dst:
            value = f"(ite {flags['b']} {bv(-1,n)} {bv(0,n)})"
            flags = {}
        elif op in ("and","xor","xorps","or","add","sar","shl","not","neg"):
            a,b = read(dst,n),read(src,n)
            operator = {"xorps":"xor","sar":"ashr"}.get(op,op)
            value = f"(bv{operator} {a})" if op in ("neg","not") else f"(bv{operator} {a} {b})"
            if op not in ("not","xorps"): flags = {}
        else: raise ValueError("unexpected instruction "+asm)
        m.write(key(dst),value,n)
        pc=nxt


def check(path,z3,profile=None):
    symbol,kind="12native_float3exp","T"
    if profile is None:
        if hashlib.sha256(path.read_bytes()).hexdigest() not in (ORIGINAL_SERVICE,SERVICE):
            raise ValueError("wrong measured service")
    else:
        check_supervised_service(path,profile)
        if profile==PUBLIC_LIFETIME:
            symbol,kind="7v3_math3exp","t"
    return check_body(path,z3,symbol,kind)


def check_body(path,z3,symbol,kind):
    trace=check_trace(path,symbol,kind)
    code=instructions(path,symbol,kind)
    base,data=rodata(path)
    # Label the same instructions by their reference PCs; rebase rodata by
    # the same amount so every RIP-relative read resolves to the actual ELF.
    shift=min(code)-0x48390
    code={pc-shift:(nxt-shift,asm) for pc,(nxt,asm) in code.items()}
    base-=shift
    if trace["symbol_bytes"]!=0x26f:
        raise ValueError("different exponential extent")
    # The range proofs use separate SMT contexts. Check that intermediate
    # code preserves every live classification flag and reduction input
    # carried over a context boundary.
    def preserved(start,end,names):
        pc=start
        while pc != end:
            pc,asm=code[pc]
            op,args=asm.split(maxsplit=1)
            if op in ("cmp","ucomiss"): continue
            dst=args.rsplit(",",1)[-1].removeprefix("%")
            if FAMILIES.get(dst,dst) in names:
                raise ValueError("overwritten exponential intermediate: "+asm)
    preserved(0x48405,0x485b6,{"rax","rcx","rdx"})
    preserved(0x48405,0x484a1,{"xmm0"})
    preserved(0x48486,0x4850c,{"rdi"})
    preserved(0x4856c,0x4859c,{"xmm1"})

    def constant(pc,op,operand):
        nxt,asm=code[pc]
        match=re.fullmatch(op+r" (-?0x[0-9a-f]+)\(%rip\),"+operand,asm)
        if not match: raise ValueError("unexpected constant instruction "+asm)
        offset=nxt+int(match[1],16)-base
        if not 0 <= offset <= len(data)-4:
            raise ValueError("exponential constant outside rodata")
        return struct.unpack_from("<I",data,offset)[0]

    def model():
        m=Lift()
        m.lines[0]="(set-logic QF_FPBV)"
        return m
    m=model()
    x=m.var("x",32)
    m.write("xmm0",x,32)
    integer_path(code,0x48390,0x48405,m,base,data)
    fp=f"((_ to_fp 8 24) {x})"
    def fp_const(v): return f"((_ to_fp 8 24) {word(bits(v))})"
    nan,low,high = f"(fp.isNaN {fp})",f"(fp.lt {fp} {fp_const(-103.97208404541016)})",f"(fp.gt {fp} {fp_const(88.72283935546875)})"
    arg=f"(ite (or {nan} {low} {high}) #x00000000 {x})"
    for reg,predicate in (("%eax",nan),("%ecx",low),("%edx",high)):
        m.checks.append(f"(= {m.read(reg,32)} (ite {predicate} #x00000001 #x00000000))")
    m.checks.extend([f"(= {m.read('xmm0',32)} {arg})",
        f"(= {m.read('xmm1',32)} (bvor #x3f000000 (bvand #x80000000 {arg})))"])
    if constant(0x48405,"movss","%xmm2")!=bits(1.4426950408889634):
        raise ValueError("different range multiplier")
    block(code,0x4840d,"mulss %xmm0,%xmm2\naddss %xmm1,%xmm2\ncvttss2si %xmm2,%esi")
    rounded=f"(fp.add RNE (fp.mul RNE {fp_const(1.4426950408889634)} ((_ to_fp 8 24) {arg})) ((_ to_fp 8 24) {m.read('xmm1',32)}))"
    m.checks.append(f"(and (fp.geq {rounded} {fp_const(-151)}) (fp.leq {rounded} {fp_const(129)}))")
    verify(m,z3,"classification and safe conversion range")

    m=model()
    rounded=m.var("rounded",32)
    fp=f"((_ to_fp 8 24) {rounded})"
    m.lines.append(f"(assert (and (fp.geq {fp} {fp_const(-151)}) (fp.leq {fp} {fp_const(129)})))")
    raw=f"((_ fp.to_sbv 32) RTZ {fp})"
    m.write("xmm2",rounded,32)
    m.write("%esi",raw,32)
    integer_path(code,0x48419,0x48486,m,base,data)
    reference=f"(ite (bvsgt {raw} {word(128)}) {word(128)} (ite (bvslt {raw} {word(-150)}) {word(-150)} {raw}))"
    m.checks.append(f"(= {m.read('%edi',32)} {reference})")
    verify(m,z3,"exponent conversion and clamp")

    block(code,0x48486,"xorps %xmm2,%xmm2\ncvtsi2ss %edi,%xmm2")
    if constant(0x4848d,"movss","%xmm1")!=bits(-0.693145751953125) or constant(0x48499,"mulss","%xmm2")!=bits(-0.000001428606765330187):
        raise ValueError("different reduction constants")
    block(code,0x48495,"mulss %xmm2,%xmm1")
    block(code,0x484a1,"addss %xmm0,%xmm1\naddss %xmm2,%xmm1\nxorps %xmm0,%xmm0")
    coefficients=(0.0001984127,0.0013888889,0.008333334,0.041666668,0.16666667,0.5,1.0,1.0)
    pc=0x484ac
    for i,c in enumerate(coefficients):
        pc=block(code,pc,"mulss %xmm1,%xmm0")
        if i<6:
            if constant(pc,"addss","%xmm0")!=bits(c): raise ValueError("different Horner coefficient")
            pc=code[pc][0]
        else:
            if i==6:
                if constant(pc,"movss","%xmm2")!=bits(c): raise ValueError("different Horner unit")
                pc=code[pc][0]
            pc=block(code,pc,"addss %xmm2,%xmm0")
    if pc!=0x4850c: raise ValueError("different polynomial end")

    m=model()
    n=m.var("n",32)
    m.lines.append(f"(assert (and (bvsge {n} {word(-150)}) (bvsle {n} {word(128)})))")
    m.write("%edi",n,32)
    integer_path(code,0x4850c,0x48568,m,base,data)
    above=f"(bvsgt {n} {word(127)})"
    below=f"(bvslt {n} {word(-126)})"
    first=f"(ite {above} {word(127)} (ite {below} (bvadd {n} {word(126)}) {n}))"
    m.checks.append(f"(= {m.read('xmm1',32)} (bvshl (bvadd {first} {word(127)}) {word(23)}))")
    block(code,0x48568,"mulss %xmm0,%xmm1")
    z=m.var("scaled_once",32)
    m.write("xmm1",z,32)
    integer_path(code,0x4856c,0x48598,m,base,data)
    m.checks.append(f"(= {m.read('xmm0',32)} (ite {below} #x00800000 #x40000000))")
    block(code,0x48598,"mulss %xmm1,%xmm0")
    twice=m.var("scaled_twice",32)
    m.write("xmm0",twice,32)
    nan,low,high=(m.var(name,1) for name in ("nan","low","high"))
    for reg,flag in (("%eax",nan),("%ecx",low),("%edx",high)):
        m.write(reg,resize(flag,1,32),32)
    integer_path(code,0x4859c,0x485fe,m,base,data)
    normal=f"(ite (or {above} {below}) {twice} {z})"
    result=f"(ite (= {nan} #b1) #x7fc00000 (ite (= {low} #b1) #x00000000 (ite (= {high} #b1) #x7f800000 {normal})))"
    m.checks.append(f"(= {m.read('xmm0',32)} {result})")
    block(code,0x485fe,"ret")
    verify(m,z3,"scale construction and result selection")
    # Reuse the binary32 proofs for commuting products and sums, replacing
    # negative coefficients with source subtractions, and canonicalizing NaNs.
    laws = Path(__file__).resolve().parents[1]/"model-decoder/check_exp_fp_laws.py"
    subprocess.run([sys.executable,"-B",laws,"--z3",z3.resolve()],check=True)
    return trace



if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    cli.add_argument("z3",type=Path)
    cli.add_argument("--candidate-profile",choices=tuple(SUPERVISED_IMAGES))
    args=cli.parse_args()
    check(args.service,args.z3,args.candidate_profile)
    print("classification, exponent, reduced polynomial, scaling and result selection checked")
