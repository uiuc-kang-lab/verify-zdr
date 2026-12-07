"""Bind the revised append and attention reads to the chronological KV history."""
import argparse
from pathlib import Path
import re
import struct
import subprocess

from check_attention_bounds import guards
from check_cache import instructions
from check_softmax_value import check as softmax
from check_sqrt_value import check as sqrt_value
from check_stack_wipe import check as stack_wipe, memset_body
from check_token import Lift, bv
from check_weight_slices import check as dispatch
from check_wipe import block, check as wipe
from compare_stack_wipe import compare, rodata


def staging(code):
    # Both input lengths are 1024 at the checked caller. min(1023,1024)+1
    # is 1024. Removing eight gives the SIMD limit of 1016 words per half.
    end = block(code,0x49130,"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x1000,%rsp
movq $0x0,(%rsp)
sub $0x1000,%rsp
movq $0x0,(%rsp)
sub $0x18,%rsp
mov %r9,%r12
mov %r8,%r15
mov %rcx,%r13
mov %rdx,%rbp
mov %rsi,0x8(%rsp)
mov %rdi,%r14
lea 0x18(%rsp),%rdi
xor %ebx,%ebx
mov $0x2000,%edx
xor %esi,%esi
call *0x58034c(%rip)
cmp %r13,%r12
mov %r13,%rax
cmovb %r12,%rax
cmp $0x7,%rax
jbe 491f8
cmp $0x3ff,%rax
mov $0x3ff,%ebx
cmovb %rax,%rbx
inc %rbx
mov %ebx,%eax
and $0x7,%eax
mov $0x8,%ecx
cmovne %rax,%rcx
sub %rcx,%rbx
xor %eax,%eax
nopl 0x0(%rax)
movups 0x0(%rbp,%rax,4),%xmm0
movups 0x10(%rbp,%rax,4),%xmm1
movups %xmm0,0x18(%rsp,%rax,4)
movups %xmm1,0x28(%rsp,%rax,4)
movups (%r15,%rax,4),%xmm0
movups 0x10(%r15,%rax,4),%xmm1
movups %xmm0,0x1018(%rsp,%rax,4)
movups %xmm1,0x1028(%rsp,%rax,4)
add $0x8,%rax
cmp %rax,%rbx
jne 491c0
lea (%r15,%rbx,4),%rax
mov $0x400,%ecx
sub %rbx,%rcx
lea 0x0(,%rbx,4),%rdx
add %rbp,%rdx
lea (%rsp,%rbx,4),%rsi
add $0x1018,%rsi
mov %r12,%rdi
sub %rbx,%rdi
mov %r13,%r8
sub %rbx,%r8
xor %r9d,%r9d
nopl 0x0(%rax)
cmp %r9,%r8
je 4936e
mov (%rdx,%r9,4),%r10d
mov %r10d,-0x1000(%rsi,%r9,4)
cmp %r9,%rdi
je 49381
mov (%rax,%r9,4),%r10d
mov %r10d,(%rsi,%r9,4)
inc %r9
cmp %r9,%rcx
jne 49230""")
    if end != 0x4925e:
        raise ValueError("staging does not reach commit")


def commit(code,z3):
    for pc,jump in ((0x49269,"je 4933b"), (0x4927b,"jne 4933b"), (0x492b2,"jb 4933b"),
                    (0x492e5,"je 492fc"), (0x492e7,"jae 49309"), (0x49302,"je 492d2"),
                    (0x49304,"jb 492c0"), (0x492dd,"je 4931a")):
        block(code,pc,jump)
    m = Lift()
    pos,layer,pair = (m.var(s) for s in ("position","layer","pair"))
    cap = bv(263*28*2048,64)
    def add(x,y): return f"(bvadd {x} {y})"
    def times(x,k): return f"(bvmul {x} {bv(k,64)})"
    used = times(add(times(pos,28),layer),2048)
    i = times(pair,2)
    cursor = add(used,i)
    for var,limit in ((pos,262),(layer,28),(pair,1024)):
        m.lines.append(f"(assert (bvult {var} {bv(limit,64)}))")
    def put(loc,x,n=64):
        m.write(loc,bv(x,n) if isinstance(x,int) else x,n)
    def expect(loc,x,n=64):
        rhs = bv(x,n) if isinstance(x,int) else x
        m.checks.append(f"(= {m.read(loc,n)} {rhs})")
    def run(start,end,taken=None):
        guards(m,code,start,end,taken or {},set())

    base = m.var("cache_base")
    for loc,x in (("0x10(%r14)",pos),("0x8(%r14)",263),("0x8(%rsp)",layer),
                  ("0x18(%r14)",layer),("0x30(%r14)",cap),("0x38(%r14)",used),
                  ("0x28(%r14)",base),("(%r14)",28)):
        put(loc,x)
    run(0x4925e,0x49281)
    block(code,0x49281,"cmpq $0x800,0x20(%r14)\njne 4933b\ncmpb $0x1,0x40(%r14)\njne 49316")
    # The active descriptor has record width 2048 and active tag 1.
    run(0x4929a,0x492be)
    block(code,0x492be,"jmp 492df")
    expect("%rdx",0)
    expect("%rdi",used)
    expect("%rsi",cap)
    expect("%rcx",base)
    put("%rdx",i)
    put("%rdi",cursor)
    first,second = (m.var(name,32) for name in ("even_word","odd_word"))
    put("0x18(%rsp,%rdx,4)",first,32)
    put("0x1c(%rsp,%rdx,4)",second,32)
    run(0x492df,0x492ee)
    expect("%rdx",i)
    expect("%rdi",cursor)
    expect("%rcx",base)
    run(0x492ee,0x49306,{0x49304:"true"})
    expect("(%rcx,%rdi,4)",first,32)
    expect("0x38(%r14)",add(cursor,bv(1,64)))
    expect("%r8",add(cursor,bv(1,64)))
    expect("%rdx",i)
    expect("%rcx",base)
    run(0x492c0,0x492df,{0x492dd:f"(= {pair} {bv(1023,64)})"})
    expect("(%rcx,%r8,4)",second,32)
    expect("0x38(%r14)",add(cursor,bv(2,64)))
    expect("%rdi",add(cursor,bv(2,64)))
    expect("%rdx",add(i,bv(2,64)))
    expect("%rcx",base)
    expect("%rsi",cap)
    expect("%rax",pos)
    expect("%r9",layer)
    block(code,0x4931a,"""mov (%r14),%rcx
dec %rcx
cmp %rcx,%r9
jne 49331
inc %rax
mov %rax,0x10(%r14)
xor %r9d,%r9d
jmp 49334
inc %r9
mov %r9,0x18(%r14)
mov $0xff,%bpl""")
    script="\n".join(m.lines+["(check-sat)",f"(assert (not (and {' '.join(m.checks)})))","(check-sat)"])
    solve(z3,script)


def solve(z3,script):
    p=subprocess.run([z3,"-in"],input=script,text=True,capture_output=True,check=True)
    if p.stdout.splitlines()!=["sat","unsat"]:
        raise ValueError("cache history obligation failed: "+p.stdout)


def history(z3):
    # Native append writes only cursor and cursor+1 per iteration. For an
    # arbitrary attention word, every other pair preserves its exact bits.
    solve(z3,"""(set-logic QF_AUFLIA)
(declare-const p Int)(declare-const l Int)(declare-const t Int)
(declare-const h Int)(declare-const k Int)(declare-const half Int)
(declare-const address Int)(declare-const pair Int)(declare-const before (Array Int Int))
(declare-const staged (Array Int Int))
(assert (and (<= 0 t p 261)(<= 0 l 27)(<= 0 h 15)(<= 0 k 127)
             (<= 0 half 1)(<= 0 pair 1023)))
(define-fun lane () Int (+ (* 128 (div h 2)) k (* half 1024)))
(define-fun used () Int (* 2048 (+ (* 28 p) l)))
(define-fun readIndex () Int (+ (* 2048 (+ (* 28 t) l)) lane))
(define-fun i () Int (* 2 pair))
(define-fun next () (Array Int Int)
 (store (store before (+ used i) (select staged i))
        (+ used i 1) (select staged (+ i 1))))
(check-sat)
(assert (not (and
 (= (+ used 2048) (* 2048 (+ (* 28 (ite (= l 27) (+ p 1) p)) (ite (= l 27) 0 (+ l 1)))))
 (=> (or (< address (+ used i)) (> address (+ used i 1)))
     (= (select next address) (select before address)))
 (<= 0 lane 2047)
 (= (select next readIndex)
    (ite (and (= t p) (= pair (div lane 2))) (select staged lane) (select before readIndex)))
 (=> (< t p) (< readIndex used))
 (=> (= t p) (= readIndex (+ used lane)))) ))
(check-sat)""")


def scores(binary,code):
    # The initial head and the back edge each load 128.0 into the sqrt
    # argument. Bounds replay proves the ordinary path through these ranges.
    base,data = rodata(binary)
    for pc,end in ((0x49477,0x494bc),(0x4974d,0x49bb1)):
        nxt,asm = code[pc]
        match = re.fullmatch(r"movss (0x[0-9a-f]+)\(%rip\),%xmm0",asm)
        if not match:
            raise ValueError("different head scale load")
        offset = nxt+int(match[1],16)-base
        if offset < 0 or data[offset:offset+4] != struct.pack("<f",128.0):
            raise ValueError("different head dimension")
        preserve_scale(code,nxt,end)
    block(code,0x494bc,"call *%rax")
    preserve_scale(code,0x494be,0x49603)
    block(code,0x49576,"xorps %xmm1,%xmm1")
    dot_recurrence(code,0x49580,0x495c2,"%xmm1","%rdi","%r12")
    block(code,0x495e0,"divss %xmm0,%xmm1")


def dot_recurrence(code,pc,end,acc,key,query):
    # Identify the four-lane unroll as four successive source additions,
    # preserving each rounded product and the arbitrary entering sum.
    def term(op,a,b):
        return op, *sorted((a,b),key=repr)
    regs = {acc:"acc"}
    def operand(x):
        if x in regs:
            return regs[x]
        match = re.fullmatch(r"(-0x[48c])?\((%[a-z0-9]+),%rax,4\)",x)
        if not match or match[2] not in (key,query):
            raise ValueError("unexpected dot operand "+x)
        lane = (12+int(match[1] or "0",16))//4
        return ("key" if match[2]==key else "query",lane)
    while pc != end:
        pc,asm = code[pc]
        op,args = asm.split()
        src,dst = re.split(r",(?![^()]*\))",args)
        if op == "movss":
            regs[dst] = operand(src)
        elif op in ("mulss","addss"):
            regs[dst] = term(op,regs[dst],operand(src))
        else:
            raise ValueError("unexpected dot operation")
    result = "acc"
    for lane in range(4):
        result = term("addss",result,term("mulss",("query",lane),("key",lane)))
    if regs[acc] != result:
        raise ValueError("different ordered dot recurrence")



def preserve_scale(code,start,end):
    pc = start
    while pc != end:
        pc,asm = code[pc]
        if asm.startswith("call") or asm.endswith(",%xmm0"):
            raise ValueError("lost live attention scale: "+asm)


def check(original,revised,z3):
    compare(original,revised)
    dispatch(revised)
    stack_wipe(revised)
    if memset_body(original,0xa3e2a) != memset_body(revised,0xa3e3a):
        raise ValueError("different scratch wipe")
    wipe(original,z3)
    code=instructions(revised,"13decoder_cache9append_kv","t")
    staging(code)
    commit(code,z3)
    history(z3)
    sqrt_value(original,z3)
    softmax(original,z3)  # Includes native bounds, weighted updates and FP laws.
    scores(original,instructions(original,"17decoder_attention3run","T"))
    print("Revised append history, grouped scores, softmax and ordered attention output checked")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("original",type=Path)
    cli.add_argument("revised",type=Path)
    cli.add_argument("z3",type=Path)
    args=cli.parse_args()
    check(args.original,args.revised,args.z3)
