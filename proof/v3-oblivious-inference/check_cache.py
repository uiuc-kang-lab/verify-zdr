"""Check the measured decoder's chronological key/value cache append."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess

from check_embedding import SERVICE
from check_sqrt import disassemble, output
from check_wipe import block


def instructions(binary,suffix,kind):
    _,_,body=disassemble(binary,suffix,kind_expected=kind)
    return {pc:(end," ".join(asm.split("#")[0].split(" <")[0].split())) for pc,(end,asm) in body.items()}


def check(binary,z3):
    if hashlib.sha256(binary.read_bytes()).hexdigest()!=SERVICE:
        raise ValueError("wrong measured service")
    step=instructions(binary,"7decoderNtB4_7Decoder4step","T")
    block(step,0x47bf5,"""mov $0x400,%ecx
mov $0x400,%r9d
mov %rbx,%rdi
mov 0xa0(%rsp),%r13
mov %r13,%rsi
lea 0x4068(%r14),%rdx
lea 0x5068(%r14),%r8
call 49130
cmp $0xff,%al
jne 480b4""")
    code=instructions(binary,"13decoder_cache9append_kv","t")
    # After allocating the stack record, initialize and copy both 1024-word
    # vectors to its consecutive halves. The SIMD trip limit is 1016.
    block(code,0x49159,"""mov %r9,%r15
mov %r8,%rbp
mov %rcx,%r12
mov %rdx,%r13
mov %rsi,(%rsp)
mov %rdi,%rbx
lea 0x8(%rsp),%rdi
xor %r14d,%r14d
mov $0x2000,%edx
xor %esi,%esi
call *0x58034f(%rip)
cmp %r12,%r15
mov %r12,%rax
cmovb %r15,%rax
cmp $0x7,%rax
jbe 491f9
cmp $0x3ff,%rax
mov $0x3ff,%r14d
cmovb %rax,%r14
inc %r14
mov %r14d,%eax
and $0x7,%eax
mov $0x8,%ecx
cmovne %rax,%rcx
sub %rcx,%r14
xor %eax,%eax
nopl 0x0(%rax,%rax,1)
movups 0x0(%r13,%rax,4),%xmm0
movups 0x10(%r13,%rax,4),%xmm1
movups %xmm0,0x8(%rsp,%rax,4)
movups %xmm1,0x18(%rsp,%rax,4)
movups 0x0(%rbp,%rax,4),%xmm0
movups 0x10(%rbp,%rax,4),%xmm1
movups %xmm0,0x1008(%rsp,%rax,4)
movups %xmm1,0x1018(%rsp,%rax,4)
add $0x8,%rax
cmp %rax,%r14
jne 491c0
lea 0x0(,%r14,4),%rax
add %rbp,%rax
mov $0x400,%ecx
sub %r14,%rcx
lea 0x0(,%r14,4),%rdx
add %r13,%rdx
lea (%rsp,%r14,4),%rsi
add $0x1008,%rsi
mov %r15,%rdi
sub %r14,%rdi
mov %r12,%r8
sub %r14,%r8
xor %r9d,%r9d
data16 data16 data16 data16 data16 cs nopw 0x0(%rax,%rax,1)
cmp %r9,%r8
je 4935c
mov (%rdx,%r9,4),%r10d
mov %r10d,-0x1000(%rsi,%r9,4)
cmp %r9,%rdi
je 4936f
mov (%rax,%r9,4),%r10d
mov %r10d,(%rsi,%r9,4)
inc %r9
cmp %r9,%rcx
jne 49240""")
    block(code,0x4926e,"""mov 0x10(%rbx),%rcx
mov $0x1,%al
cmp 0x8(%rbx),%rcx
je 4934a
mov $0x3,%al
mov (%rsp),%r9
cmp 0x18(%rbx),%r9
jne 4934a
cmpq $0x800,0x20(%rbx)
jne 4934a
cmpb $0x1,0x40(%rbx)
jne 49326
mov 0x30(%rbx),%rsi
mov 0x38(%rbx),%rdi
mov %rsi,%rdx
sub %rdi,%rdx
mov $0x1,%al
cmp $0x800,%rdx
jb 4934a
mov 0x28(%rbx),%rax
xor %edx,%edx
jmp 492ef""")
    block(code,0x492d0,"""mov 0xc(%rsp,%rdx,4),%edi
mov %edi,(%rax,%r8,4)
inc %r8
mov %r8,0x38(%rbx)
mov %r8,%rdi
add $0x2,%rdx
cmp $0x800,%rdx
je 4932a
mov %rsi,%r8
cmp %rsi,%rdi
je 4930c
jae 49319
mov 0x8(%rsp,%rdx,4),%r8d
mov %r8d,(%rax,%rdi,4)
inc %rdi
mov %rdi,0x38(%rbx)
mov %rdi,%r8
mov %rsi,%rdi
cmp %rsi,%r8
je 492e2
jb 492d0""")
    block(code,0x4932a,"""mov (%rbx),%rax
dec %rax
cmp %rax,%r9
jne 49341
inc %rcx
mov %rcx,0x10(%rbx)
xor %r9d,%r9d
jmp 49344
inc %r9
mov %r9,0x18(%rbx)
mov $0xff,%al""")
    if not re.search(r"^0*5c94d0\s+\S+\s+R_X86_64_RELATIVE\s+a3e2a$",output("readelf","-Wr",binary),re.M):
        raise ValueError("wrong memset relocation")
    capacity_induction(z3)
    print("checked two 1024-word tensors and every destination pair across 262 rounds and 28 layers")


def capacity_induction(z3):
    # Arithmetic lift of the guards above. Check every pair, including the
    # final record of the final round and the transition to the next layer.
    smt="""(set-logic QF_LIA)
(declare-const pos Int)
(declare-const layer Int)
(declare-const pair Int)
(assert (and (<= 0 pos) (< pos 262) (<= 0 layer) (< layer 28) (<= 0 pair) (< pair 1024)))
(define-fun used () Int (* 2048 (+ (* 28 pos) layer)))
(define-fun capacity () Int (* 2048 28 263))
(define-fun i () Int (* 2 pair))
(define-fun cursor () Int (+ used i))
(define-fun next-pos () Int (ite (= layer 27) (+ pos 1) pos))
(define-fun next-layer () Int (ite (= layer 27) 0 (+ layer 1)))
(check-sat)
(assert (not (and (< pos 263) (<= 2048 (- capacity used))
  (<= 0 cursor) (< cursor capacity) (< (+ cursor 1) capacity)
  (< (+ i 1) 2048) (= (= (+ i 2) 2048) (= pair 1023))
  (= (+ cursor 2) (+ used (* 2 (+ pair 1))))
  (< (* 4 (+ cursor 2)) 18446744073709551616)
  (= (+ used 2048) (* 2048 (+ (* next-pos 28) next-layer)))) ))
(check-sat)"""
    p=subprocess.run([z3,"-in"],input=smt,text=True,capture_output=True,check=True)
    if p.stdout.splitlines()!=["sat","unsat"]:
        raise ValueError("cache capacity induction failed")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    cli.add_argument("z3",type=Path)
    args=cli.parse_args()
    check(args.service,args.z3)
