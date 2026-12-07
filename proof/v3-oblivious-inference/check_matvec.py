"""Lift the emitted BF16 matvec loop counters and addresses to bitvectors."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import sys

from check_embedding import SERVICE
from check_sqrt import disassemble

# (input width, output rows) across Q, K/V, attention output, MLP and logits.
SHAPES = ((1024,2048),(1024,1024),(2048,1024),(1024,3072),(3072,1024),(1024,151936))
SIMD = {"xorps","pxor","punpckhwd","punpcklwd","mulps","addps","movaps","addss","shufps","unpckhpd"}


def number(value):
    return f"(_ bv{value} 64)"


def add(a,b):
    return f"(bvadd {a} {b})"


def mul(a,b):
    return f"(bvmul {a} {b})"


def lift(code, width, rows):
    # Start at the first group of an arbitrary row or a loop back edge.
    # Register names follow the measured BF16 dispatch at 0x48919.
    stride = number(2*width)
    row_offset = mul("row",stride)
    group_offset = mul("grp",number(16))
    weight_ptr = add("weights",row_offset)
    regs = dict(r14=add(row_offset,number(16)),rdi=group_offset,rax=number(2*width*rows),
                r11=weight_ptr,r12="inputs",r10=stride,rcx="outputs",r15="row",rdx=stride,
                rbx=f"(bvneg {row_offset})",rsp="stack")
    checks, reads, writes = [], [], []
    def arg(s):
        if s.startswith("$"):
            return number(int(s[1:],0))
        return regs[s.removeprefix("%")]
    def addr(s):
        m = re.fullmatch(r"(0x[0-9a-f]+)?\(%(\w+)(?:,%(\w+),(\d+))?\)",s)
        if not m:
            raise ValueError("unknown address " + s)
        offset,base,index,scale = m.groups()
        result = regs[base]
        if index:
            result = add(result,mul(regs[index],number(int(scale))))
        return add(result,number(int(offset or "0",0)))
    cmp = None
    pc = 0x48950
    while pc < 0x489f6:
        nxt, asm = code[pc]
        op, args = asm.split(maxsplit=1)
        args = args.split(" <",1)[0]
        parts = re.split(r",(?![^()]*\))",args)
        if op in SIMD:
            if not all(re.fullmatch(r"%xmm\d+|\$0x[0-9a-f]+",p) for p in parts):
                raise ValueError("SIMD instruction reads scalar state or memory")
        elif op in ("movdqu","movups") and re.fullmatch(r"%xmm\d+",parts[1]):
            reads.append(addr(parts[0]))
        elif op == "movss" and re.fullmatch(r"%xmm\d+",parts[0]):
            writes.append(addr(parts[1]))
        elif op == "lea":
            regs[parts[1][1:]] = addr(parts[0])
        elif op in ("inc","add","sub"):
            d = parts[-1]
            left = arg(d)
            right = number(1) if op=="inc" else arg(parts[0])
            regs[d[1:]] = f"({'bvsub' if op=='sub' else 'bvadd'} {left} {right})"
            cmp = None
        elif op == "cmp":
            src,dst = parts
            cmp = (arg(dst),number(rows) if src=="(%rsp)" else arg(src))
        elif (pc,op,args) in ((0x48957,"ja","48a05"),(0x48991,"jne","48950"),(0x489f0,"jne","48940")):
            a,b = cmp
            if op=="ja":
                checks.append(f"(bvule {a} {b})")
            else:
                expected = "last_group" if pc==0x48991 else "last_row"
                checks.append(f"(= (= {a} {b}) {expected})")
        else:
            raise ValueError("unclassified instruction " + asm)
        pc = nxt
    expected_reads = [add(weight_ptr,group_offset), add("inputs",mul(group_offset,number(2)))]
    expected_reads.append(add(expected_reads[-1],number(16)))
    if len(reads)!=3 or len(writes)!=1:
        raise ValueError("different matrix access count")
    checks.extend(f"(= {a} {b})" for a,b in zip(reads,expected_reads))
    checks.append(f"(= {writes[0]} {add('outputs',mul('row',number(4)))})")
    next_offset = mul(add("row",number(1)),stride)
    for register, expected in dict(r11=add("weights",next_offset),r14=add(next_offset,number(16)),
                                   rbx=f"(bvneg {next_offset})",r15=add("row",number(1)),
                                   rdi=mul(add("grp",number(1)),number(16))).items():
        checks.append(f"(= {regs[register]} {expected})")
    declarations = "\n".join(f"(declare-const {v} (_ BitVec 64))" for v in ("row","grp","weights","inputs","outputs","stack"))
    return f"""(set-logic QF_BV)
{declarations}
(assert (bvult row {number(rows)}))
(assert (bvult grp {number(width//8)}))
(define-fun last_row () Bool (= row {number(rows-1)}))
(define-fun last_group () Bool (= grp {number(width//8-1)}))
(check-sat)
(assert (not (and {' '.join(checks)})))
(check-sat)
"""


def check_frame(code):
    # Exact initialisation for the public BF16 tag (=2), followed by row
    # setup. The descriptor holds (tag, weight base, weight byte length).
    blocks = ((0x48600, """push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
push %rax
mov %r8,(%rsp)
mov %rsi,%r12
mov (%rdi),%rax
mov %rdx,%r10
shr $0x3,%r10
test %rax,%rax
je 48799
cmp $0x1,%eax
jne 48919"""), (0x48919, """mov 0x8(%rdi),%r11
mov 0x10(%rdi),%rax
shl $0x4,%r10
add %rdx,%rdx
mov $0x10,%r14d
xor %ebx,%ebx
xorps %xmm0,%xmm0
xor %r15d,%r15d
cs nopw 0x0(%rax,%rax,1)
xor %edi,%edi
xorps %xmm2,%xmm2
xorps %xmm1,%xmm1
nopl 0x0(%rax,%rax,1)"""), (0x489f6, """add $0x8,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret"""))
    for pc, lines in blocks:
        for line in lines.splitlines():
            pc, asm = code[pc]
            if " ".join(asm.split(" <",1)[0].split()) != line:
                raise ValueError("different matrix entry, row setup or return")


def check_values(code):
    # Each unpack interleaves a zero low word with a loaded BF16 high word.
    # The two packed products round before either four-lane sum is updated.
    group = """movdqu (%r11,%rdi,1),%xmm3
pxor %xmm4,%xmm4
punpckhwd %xmm3,%xmm4
pxor %xmm5,%xmm5
punpcklwd %xmm3,%xmm5
movups (%r12,%rdi,2),%xmm3
mulps %xmm5,%xmm3
addps %xmm3,%xmm2
movups 0x10(%r12,%rdi,2),%xmm3
mulps %xmm4,%xmm3
addps %xmm3,%xmm1"""
    pc = 0x4895d
    for expected in group.splitlines():
        pc, asm = code[pc]
        if " ".join(asm.split()) != expected:
            raise ValueError("different eight-lane BF16 update")
    if pc != 0x4898a:
        raise ValueError("different group boundary")

    # Symbolic lanes after the last group. Normalize only operand exchange
    # under canonical NaN equality. Keep the initial +0 and every rounding.
    def plus(a, b):
        left, right = sorted((a, b))
        return f"add({left},{right})"

    lanes = tuple(f"s{i}" for i in range(8))
    regs = {"%xmm0": ("+0",) * 4, "%xmm2": lanes[:4], "%xmm1": lanes[4:]}
    pc = 0x48993
    while pc < 0x489da:
        pc, asm = code[pc]
        op, args = asm.split()
        parts = args.split(",")
        src, dst = parts[-2:]
        value = regs[src]
        if op == "movaps":
            regs[dst] = value
        elif op == "addss":
            old = regs[dst]
            regs[dst] = (plus(old[0], value[0]),) + old[1:]
        elif op == "unpckhpd":
            regs[dst] = regs[dst][2:] + value[2:]
        elif op == "shufps":
            imm = int(parts[0].removeprefix("$"), 0)
            old = regs[dst]
            regs[dst] = tuple((old if i < 2 else value)[(imm >> (2*i)) & 3]
                              for i in range(4))
        else:
            raise ValueError("unclassified matrix reduction " + asm)
    end, store = code[pc]
    expected = "+0"
    for lane in lanes:
        expected = plus(expected, lane)
    if (pc != 0x489da or end != 0x489e0
            or " ".join(store.split()) != "movss %xmm1,(%rcx,%r15,4)"
            or regs["%xmm1"][0] != expected):
        raise ValueError("different ordered matrix row result")


def check(binary,z3):
    if hashlib.sha256(binary.read_bytes()).hexdigest()!=SERVICE:
        raise ValueError("different measured service")
    _,_,code = disassemble(binary,"7decoder6matvec",kind_expected="t")
    check_frame(code)
    check_values(code)
    laws = Path(__file__).resolve().parents[1] / "model-decoder/check_exp_fp_laws.py"
    subprocess.run([sys.executable, "-B", laws, "--z3", z3.resolve()], check=True)
    for width,rows in SHAPES:
        result = subprocess.run([z3,"-in"],input=lift(code,width,rows),text=True,capture_output=True,check=True)
        if result.stdout.splitlines()!=["sat","unsat"]:
            raise ValueError(f"matrix induction failed for {width} by {rows}: {result.stdout}")
    print("BF16 ordered row value and address induction passed for all six matrix shapes")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    cli.add_argument("z3",type=Path)
    args = cli.parse_args()
    check(args.service,args.z3)
