"""Check the measured x86 memset for arbitrary public length and alignment."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess

from check_embedding import SERVICE
from check_sqrt import disassemble, output


def code_for(path):
    symbols = output("nm","-n",path)
    if not re.search(r"^0*a3e2a T memset$",symbols,re.M):
        raise ValueError("different memset entry")
    asm = output("objdump","-dw","--start-address=0xa3e2a","--stop-address=0xa3eee",path)
    code={}
    cursor=0xa3e2a
    for line in asm.splitlines():
        fields=line.strip().split("\t")
        if len(fields)!=3:
            continue
        pc=int(fields[0][:-1],16)
        raw=bytes.fromhex(fields[1])
        if pc!=cursor:
            raise ValueError("incomplete disassembly")
        cursor+=len(raw)
        code[pc]=(cursor," ".join(fields[2].split(" <",1)[0].split()))
        if pc==0xa3ed1 and raw!=bytes.fromhex("f348ab"):
            raise ValueError("expected REP STOSQ")
    if cursor!=0xa3eee:
        raise ValueError("wrong memset extent")
    return code


def block(code,pc,lines):
    for expected in lines.splitlines():
        pc,asm=code[pc]
        if asm!=expected:
            raise ValueError("different instruction: "+asm)
    return pc


def check_small(code,length):
    pc=0xa3e42
    covered=set()
    predicate=None
    while pc!=0xa3eb6:
        pc,asm=code[pc]
        if asm=="test %edx,%edx":
            predicate=length==0
        elif m:=re.fullmatch(r"cmp \$(0x[0-9a-f]+),%edx",asm):
            predicate=length<=int(m[1],16)
        elif asm in ("je a3eb6","jbe a3eb6"):
            if predicate is None:
                raise ValueError("unknown branch")
            if predicate:
                pc=0xa3eb6
            predicate=None
        else:
            m=re.fullmatch(r"mov %(sil|ax|eax|rax),(-?0x[0-9a-f]+)?\(%rdi(,%rdx,1)?\)",asm)
            if not m:
                raise ValueError("unexpected short wipe instruction "+asm)
            begin=int(m[2] or "0",0)+(length if m[3] else 0)
            width={"sil":1,"ax":2,"eax":4,"rax":8}[m[1]]
            covered.update(range(begin,begin+width))
    if covered!=set(range(length)):
        raise ValueError("short wipe extent differs")


def check_generation_calls(path):
    _,_,body=disassemble(path,"9v3_decode8generate")
    code={pc:(end," ".join(asm.split("#",1)[0].split(" <",1)[0].split()))
          for pc,(end,asm) in body.items()}
    block(code,0x4a07e,"""mov %r9,%r15
mov %r8,%r14
mov %rcx,0x10(%rsp)
mov %rdx,0x20(%rsp)
mov %rsi,%rbx
mov %rdi,0x40(%rsp)
mov 0x48(%rsi),%rdx
test %rdx,%rdx
je 4a0af
mov 0x40(%rbx),%rdi
shl $0x2,%rdx
xor %esi,%esi
call *0x57f421(%rip)
lea 0x68(%rbx),%r12
movq $0x0,0x50(%rbx)
movb $0x1,0x58(%rbx)
xorps %xmm0,%xmm0
movups %xmm0,0x28(%rbx)
mov $0x11000,%edx
mov %r12,%rdi
xor %esi,%esi
call *0x57f3fa(%rip)
test %r15,%r15
je 4a3d9
mov %r12,0x38(%rsp)
mov %rbx,0x28(%rsp)
lea 0x28(%rbx),%rax
mov %rax,0x30(%rsp)""")
    block(code,0x4a2dd,"""mov %r8,%r13
mov %rdi,%r12
mov 0x28(%rsp),%rbx
mov 0x48(%rbx),%rdx
test %rdx,%rdx
je 4a301
mov 0x40(%rbx),%rdi
shl $0x2,%rdx
xor %esi,%esi
call *0x57f1cf(%rip)
movq $0x0,0x50(%rbx)
movb $0x1,0x58(%rbx)
xorps %xmm0,%xmm0
mov 0x30(%rsp),%rax
movups %xmm0,(%rax)
lea 0x59b0b(%rip),%rbx
mov $0x11000,%edx
mov 0x38(%rsp),%rdi
xor %esi,%esi
call *%rbx
shl $0x2,%r15
mov %r14,%rdi
xor %esi,%esi
mov %r15,%rdx
call *%rbx""")
    if "# a3e2a <memset>" not in body[0x4a318][1] or not re.search(
            r"^0*5c94d0\s+\S+\s+R_X86_64_RELATIVE\s+a3e2a$",output("readelf","-Wr",path),re.M):
        raise ValueError("different generation memset target")


def check(path,z3):
    if hashlib.sha256(path.read_bytes()).hexdigest()!=SERVICE:
        raise ValueError("different service")
    check_generation_calls(path)
    code=code_for(path)
    block(code,0xa3e2a,"""movzbq %sil,%rax
movabs $0x101010101010101,%r8
imul %r8,%rax
cmp $0x7e,%rdx
ja a3eba""")
    block(code,0xa3eb6,"mov %rdi,%rax\nret")
    for n in range(127):
        check_small(code,n)
    block(code,0xa3eba,"""test $0xf,%edi
mov %rdi,%r8
mov %rax,-0x8(%rdi,%rdx,1)
mov %rdx,%rcx
jne a3ed8
shr $0x3,%rcx
rep stos %rax,%es:(%rdi)
mov %r8,%rax
ret
xor %edx,%edx
sub %edi,%edx
and $0xf,%edx
mov %rax,(%rdi)
mov %rax,0x8(%rdi)
sub %rdx,%rcx
add %rdx,%rdi
jmp a3ecd""")
    # Valid nonwrapping range; work in offsets from the common base.
    # STOSQ with DF=0 covers [skip,end) in forward 8-byte steps.
    smt="""(set-logic QF_LIA)
(declare-const n Int)
(declare-const alignment Int)
(declare-const i Int)
(assert (and (>= n 127) (<= 0 alignment) (< alignment 16)))
(define-fun skip () Int (mod (- alignment) 16))
(define-fun end () Int (+ skip (* 8 (div (- n skip) 8))))
(define-fun written () Bool
  (or (and (distinct alignment 0) (<= 0 i) (< i 16))
      (and (<= skip i) (< i end))
      (and (<= (- n 8) i) (< i n))))
(check-sat)
(assert (not (and (<= 0 skip) (<= skip end) (<= end n)
                  (= written (and (<= 0 i) (< i n))))))
(check-sat)"""
    result=subprocess.run([z3,"-in"],input=smt,text=True,capture_output=True,check=True)
    if result.stdout.splitlines()!=["sat","unsat"]:
        raise ValueError("large wipe coverage failed")
    print("exact wipe extent and public address schedule for every length and base alignment")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    cli.add_argument("z3",type=Path)
    args=cli.parse_args()
    check(args.service,args.z3)
