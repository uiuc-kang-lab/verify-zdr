"""Compare the measured softmax fold with attention_kernels.rs for every V3 length."""
import argparse
import hashlib
import re
from pathlib import Path
import subprocess

from check_attention_bounds import check as check_bounds
from check_cache import instructions
from check_embedding import SERVICE
from check_exp_value import check as check_exp_value
from check_wipe import block


def check_selection(code, z3, start=0x49634, base="%rdi"):
    block(code,start,f"""mov %ecx,%edx
movd %ecx,%xmm0
movss 0x4({base},%rax,4),%xmm1
xor %esi,%esi
ucomiss %xmm0,%xmm1
seta %sil
movd %xmm1,%ecx
neg %esi
mov %esi,0x24(%rsp)
xor %edx,%ecx
and 0x24(%rsp),%ecx
xor %edx,%ecx""")
    # UCOMISS sets both CF and ZF on unordered inputs. SETA requires
    # both flags clear. Keep both NaN words as bits through mask selection.
    script = """(set-logic QF_FPBV)
(declare-const old (_ BitVec 32))
(declare-const score (_ BitVec 32))
(define-fun a () (_ FloatingPoint 8 24) ((_ to_fp 8 24) old))
(define-fun b () (_ FloatingPoint 8 24) ((_ to_fp 8 24) score))
(define-fun unordered () Bool (or (fp.isNaN a) (fp.isNaN b)))
(define-fun carry () Bool (or unordered (fp.lt b a)))
(define-fun zero () Bool (or unordered (fp.eq b a)))
(define-fun mask () (_ BitVec 32)
  (bvneg (ite (not (or carry zero)) #x00000001 #x00000000)))
(define-fun result () (_ BitVec 32) (bvxor old (bvand mask (bvxor score old))))
(check-sat)
(assert (distinct result (ite (fp.lt a b) score old)))
(check-sat)"""
    result = subprocess.run([z3,"-in"],input=script,text=True,capture_output=True,check=True)
    if result.stdout.splitlines() != ["sat","unsat"]:
        raise ValueError("native maximum selection differs from ordered strict comparison")


def check_length(code, length):
    # Intern expressions so equality checks exact operand order without
    # recursively copying a growing maximum or denominator expression.
    terms = {}
    def term(op,*args):
        key = (op,*args)
        return terms.setdefault(key,len(terms))
    original = [term("score",i) for i in range(length)]
    buffer = original.copy()
    previous = term("bits",0xff800000)
    zero = term("bits",0)
    for word in buffer:
        previous = term("strict maximum",previous,word)
    # Each XMM value here lists the live low lanes. A scalar instruction
    # only consumes lane zero. Every packed input below defines four lanes.
    xmm = {"%xmm2":[zero]*4}
    spills = {"0x44(%rsp)":[previous]}
    def execute(start,end,index):
        pc = start
        while pc != end:
            pc,instruction = code[pc]
            op,args = instruction.split(maxsplit=1)
            if op == "call":
                if args != "*0x5804a4(%rip)":
                    raise ValueError("unexpected softmax callee")
                result = term("exp",xmm["%xmm0"][0])
                xmm.clear()
                xmm["%xmm0"] = [result]
                continue
            if op == "mov" and args == "0x30(%rsp),%rdi":
                continue  # Score pointer restoration in check_attention_bounds.
            if op == "shufps":
                if args != "$0x0,%xmm2,%xmm0":
                    raise ValueError("incorrect denominator broadcast")
                xmm["%xmm0"] = [xmm["%xmm2"][0]]*4
                continue
            # Indexed addresses contain operand commas.
            src,dst = re.split(r",(?![^()]*\))",args)
            width = 4 if op in ("movaps","movups","divps") else 1
            def score_address(operand):
                return operand in ("0x4(%rdi,%r15,4)","(%rdi,%rax,4)")
            def read(operand):
                if operand.startswith("%xmm"): return xmm[operand][:width]
                if score_address(operand): return buffer[index:index+width]
                return spills[operand][:width]
            value = read(src)
            if len(value) != width:
                raise ValueError("undefined source lanes")
            if op in ("subss","addss","divss","divps"):
                old = read(dst)
                value = [term(op[:3],a,b) for a,b in zip(old,value)]
            elif op not in ("movaps","movss","movups"):
                raise ValueError("unclassified softmax operation "+instruction)
            if len(value) != width: raise ValueError("undefined destination lanes")
            if dst.startswith("%xmm"):
                # A scalar arithmetic operation preserves higher destination
                # lanes. The denominator spill moves all four.
                xmm[dst] = value + xmm.get(dst,[])[width:]
            elif score_address(dst):
                buffer[index:index+width] = value
            elif dst == "0xb0(%rsp)":
                spills[dst] = value
            else:
                raise ValueError("unclassified softmax store "+instruction)
    for i in range(length):
        execute(0x49671,0x496a4,i)
    vector_end = length - length%4
    if vector_end:
        execute(0x496c6,0x496cd,0)
        for i in range(0,vector_end,4):
            execute(0x496d7,0x496e2,i)
    for i in range(vector_end,length):
        execute(0x496f3,0x49701,i)

    maximum = term("bits",0xff800000)
    for word in original:
        maximum = term("strict maximum",maximum,word)
    numerators = [term("exp",term("sub",word,maximum)) for word in original]
    denominator = zero
    for numerator in numerators:
        denominator = term("add",denominator,numerator)
    if buffer != [term("div",n,denominator) for n in numerators]:
        raise ValueError(f"softmax differs from reference at score length {length}")


def check(path,z3):
    if hashlib.sha256(path.read_bytes()).hexdigest() != SERVICE:
        raise ValueError("unexpected measured service")
    check_bounds(path,z3)
    check_exp_value(path,z3)
    code = instructions(path,"17decoder_attention3run","T")
    block(code,0x4961e,"mov $0xff800000,%ecx")
    block(code,0x49663,"mov %ecx,0x44(%rsp)\nxorps %xmm2,%xmm2")
    check_selection(code,z3)
    for length in range(1,263):
        check_length(code,length)
    print("262 native softmax lengths match the ordered source recurrence including the checked exponential")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    cli.add_argument("z3",type=Path)
    args = cli.parse_args()
    check(args.service,args.z3)
