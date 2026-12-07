"""Lift the pinned client's native byte-step and check bounded text decoding."""
import argparse
from pathlib import Path
import re
import struct
import subprocess
import tempfile

from check_cache import instructions
from check_client_reply import check as reply, solve
from check_rounds import FAMILIES, width
from check_wipe import block
from compare_stack_wipe import relocations, rodata, symbols


# These cuts join the common append path with an emission of 0..6 bytes.
CUTS = {0x5c14ce,0x5c15b5,0x5c1690,0x5c17de}


def reg(x):
    return FAMILIES[x.removeprefix("%")]


def narrow(x,n):
    return f"((uint{n*8}_t)({x}))"


def address(x):
    m=re.fullmatch(r"(0x[0-9a-f]+)?\((%\w+)(?:,(%\w+),1)?\)",x)
    if not m: raise ValueError("unknown address "+x)
    return "+".join([reg(m[2]),m[1] or "0"]+([reg(m[3])] if m[3] else []))


def read(x,n):
    if x.startswith("$"): return narrow(x[1:],n)
    if x.startswith("%"): return narrow(reg(x),n)
    return f"load(mem,{address(x)},{n})"


def write(x,n,value):
    if not x.startswith("%"): return f"store(mem,{address(x)},{n},{value});"
    dst=reg(x)
    if dst not in ("rax","rsi","rbp","r9","r11"):
        raise ValueError("byte step overwrites live outer register "+dst)
    low=narrow(value,n)
    if n<4: low=f"(({dst} & ~UINT64_C({(1<<(8*n))-1})) | {low})"
    return f"{dst}={low};"


def byte_program(client,code):
    base,data=rodata(client)
    block(code,0x5c1531,"""lea -0x50eeb8(%rip),%r10
movslq (%r10,%r9,4),%r9
add %r10,%r9
jmp *%r9""")
    addr=code[0x5c1531][0]-0x50eeb8
    table=[addr+i for i in struct.unpack_from("<21i",data,addr-base)]
    start=0x5c14f0
    queue=[start]
    emitted={}
    while queue:
        pc=queue.pop()
        if pc in emitted or pc in CUTS: continue
        nxt,asm=code[pc]
        op,_,args=asm.partition(" ")
        p=re.split(r",(?![^()]*\))",args)
        src,dst=p[0],p[-1]
        n=next((width(x) for x in reversed(p) if x.startswith("%")),{"movb":1,"movw":2,"movl":4,"movq":8}.get(op))
        dest=[nxt]
        if pc==0x5c1531:
            dest=table
            stmt="switch(r9) {"+ "".join(f"case {i}:r9=0x{d:x};goto L{d:x};" for i,d in enumerate(table))+"default:abort();}"
        elif op in ("mov","movb","movw","movl","movq","movzbl"):
            stmt=write(dst,n,read(src,1 if op=="movzbl" else n))
        elif op=="lea":
            stmt=write(dst,n,address(src))
        elif op in ("and","xor","add","inc","shl"):
            operator={"and":"&","xor":"^","add":"+","inc":"+","shl":"<<"}[op]
            val="0" if op=="xor" and src==dst else f"((uint64_t){read(dst,n)} {operator} {('1' if op=='inc' else read(src,n))})"
            stmt=write(dst,n,val)+" flags_valid=0;"
        elif op in ("cmp","test"):
            a,b=read(dst,n),read(src,n)
            stmt=(f"a={a};b={b};" if op=="cmp" else f"a={a}&{b};b=0;")+f"sign=UINT64_C(1)<<{8*n-1};flags_valid=1;"
        elif op=="setb":
            stmt="if(!flags_valid)abort();"+write(dst,n,"a<b")
        elif op.startswith("j"):
            target=int(args,16)
            dest=[target]
            if op=="jmp":
                stmt=f"goto L{target:x};"
            else:
                condition={"je":"a==b","jne":"a!=b","ja":"a>b","jae":"a>=b","jbe":"a<=b",
                           "jge":"(a^sign)>=(b^sign)","jns":"((a-b)&sign)==0","js":"((a-b)&sign)!=0"}[op]
                stmt=f"if(!flags_valid)abort();if({condition})goto L{target:x};"
                dest.append(nxt)
        elif op in ("nop","nopl"):
            stmt=""
        else: raise ValueError("unsupported byte operation "+asm)
        if not (op=="jmp" or pc==0x5c1531): stmt+=f"goto L{nxt:x};"
        emitted[pc]=stmt
        queue.extend(dest)
    return "\n".join(f"L{pc:x}: {stmt}" for pc,stmt in sorted(emitted.items()))


def composition(client,code,z3):
    names,slots=symbols(client),relocations(client)
    if slots[0x9d7da8]!=0x5c1400:
        raise ValueError("different push target")
    rel=subprocess.check_output(["readelf","-Wr",client],text=True)
    nm=subprocess.check_output(["nm","-n",client],text=True)
    if not (re.search(r"^0*9d8a28\s+\w+\s+R_X86_64_IRELATIVE\s+8ed6a0$",rel,re.M)
            and re.search(r"^0*8ed6a0 i memset$",nm,re.M)):
        raise ValueError("different zero-fill resolver")
    outer=instructions(client,names[0x5c1dc0],"T")
    # Save the arguments and clear exactly the output suffix using memset.
    block(code,0x5c1400,"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x18,%rsp
mov %r9d,%ebp
mov %r8,%r12
mov %rcx,%r14
mov %edx,%r13d
mov %rsi,%r15
mov %rdi,%rbx
test %r8,%r8
je 5c1433
mov %r14,%rdi
xor %esi,%esi
mov %r12,%rdx
call *0x4175f5(%rip)""")
    # Load successive piece bytes. Advance the source index once per transition.
    block(code,0x5c1494,"""mov %rbx,%rax
add $0x18,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret
sub %ecx,%edx
jne 5c14b2
xor %esi,%esi
mov %rsi,0x8(%rbx)
jmp 5c144d
mov (%r15),%rax
mov %r12,%rsi
neg %rsi
mov %rsi,0x8(%rsp)
lea -0x22983f(%rip),%r8
xor %r13d,%r13d
xor %edi,%edi
jmp 5c14e7
mov %rax,%r9
xor %eax,%eax
mov %rax,%rsi
add %rdi,%rsi
inc %r13
mov %r9,%rax
mov %rsi,%rdi
cmp %rdx,%r13
je 5c14ac
lea (%rcx,%r13,1),%rsi
movzbl (%r8,%rsi,1),%esi""")
    # A new pending lead preserves its count across the capacity check.
    block(code,0x5c15b5,"""mov %r12,%rsi
sub %rdi,%rsi
cmp %rsi,%rax
jbe 5c16a2
jmp 5c179f""")
    # With sufficient capacity and 1..6 emitted bytes the scalar path is taken.
    block(code,0x5c1690,"""xor %r9d,%r9d
mov %r12,%rsi
sub %rdi,%rsi
cmp %rsi,%rax
ja 5c179f
test %rax,%rax
je 5c14d1
mov %r9,0x10(%rsp)
mov %r12,%rbp
sub %rdi,%r12
mov $0x0,%esi
cmovb %rsi,%r12
lea -0x1(%rax),%rsi
cmp %rsi,%r12
cmovae %rsi,%r12
mov $0x0,%esi
cmp $0x10,%r12
jb 5c1713""")
    # Iteration j copies scratch[j] to output[used+j] then tests n-(j+1).
    block(code,0x5c1713,"""mov %r15,%r12
mov %rbx,%r15
mov %rdx,%rbx
mov %rcx,%rdx
mov %r8,%rcx
lea (%rsp,%rsi,1),%r11
mov %r14,%r8
lea (%r14,%rsi,1),%r9
neg %rsi
mov %rbp,%r14
cmp %rbp,%rdi
cmovb %rdi,%r14
add 0x8(%rsp),%r14
nop
cmp %rsi,%r14
je 5c17cb
movzbl (%r11),%r10d
mov %r10b,(%r9,%rdi,1)
inc %r11
dec %rsi
inc %r9
mov %rax,%r10
add %rsi,%r10
jne 5c1740
mov %r8,%r14
mov %rcx,%r8
mov %rdx,%rcx
mov %rbx,%rdx
mov %r15,%rbx
mov %r12,%r15
mov %rbp,%r12
mov 0x10(%rsp),%r9
jmp 5c14d3""")
    # Pass the same decoder state to each push on the remaining output slice.
    block(outer,0x5c1dc0,"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x28,%rsp
mov %r9d,%r15d
mov %r8,%rax
mov %rcx,%r14
mov %rdx,%r13
mov %rsi,0x20(%rsp)
mov %rdi,%rbx
test %r8,%r8
mov %r8,0x8(%rsp)
je 5c1dff
mov %r14,%rdi
xor %esi,%esi
mov %rax,%rdx
call *0x416c2e(%rip)
mov 0x8(%rsp),%rax
movl $0x0,0x18(%rsp)
movq $0x0,0x10(%rsp)
test %r13,%r13
je 5c1eca
mov %r14,%rbp
xor %r12d,%r12d
movzbl %r15b,%r15d
xor %r14d,%r14d
cs nopw 0x0(%rax,%rax,1)
mov %rax,%r8
sub %r12,%r8
jb 5c1f2d
lea (%r12,%rbp,1),%rcx
mov 0x20(%rsp),%rax
mov (%rax,%r14,4),%edx
mov %rbx,%rdi
lea 0x10(%rsp),%rsi
mov %r15d,%r9d
call *0x415f4e(%rip)
cmpb $0x1,(%rbx)
je 5c1ef7
add 0x8(%rbx),%r12
inc %r14
cmp %r14,%r13
mov 0x8(%rsp),%rax
jne 5c1e30
cmp %rax,%r12
ja 5c1f43
mov %rbp,%r14
mov %rax,%r15
sub %r12,%r15
je 5c1ed5
mov %r14,%rbp
lea (%r14,%r12,1),%r13
xor %r14d,%r14d
mov %r13,%rdi
xor %esi,%esi
mov %r15,%rdx
call *0x416b88(%rip)
cmpq $0x0,0x10(%rsp)
je 5c1f11
cmp $0x3,%r15
mov 0x8(%rsp),%rax
mov %rbp,%r14
jb 5c1edd
movw $0xbfef,0x0(%r13)
movb $0xbd,0x2(%r13)
mov $0x3,%r14d
jmp 5c1f11""")
    # Clear the whole output on push error. Success returns used plus the tail.
    block(outer,0x5c1ef7,"""mov 0x8(%rsp),%rdx
test %rdx,%rdx
je 5c1f1b
mov %rbp,%rdi
xor %esi,%esi
call *0x416b1c(%rip)
jmp 5c1f1b
xor %r14d,%r14d
add %r12,%r14
mov %r14,0x8(%rbx)
movb $0x0,(%rbx)
mov %rbx,%rax
add $0x28,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")
    # Global capacity follows from the three-byte reserve checked by tables().
    # The local scalar index and the assembly's negated index agree modulo 2^64.
    solve(z3,"""(set-logic QF_BV)
(declare-const cap (_ BitVec 64))(declare-const used (_ BitVec 64))
(declare-const n (_ BitVec 64))(declare-const j (_ BitVec 64))
(assert (and (bvule used cap) (bvule cap (_ bv1024 64))
 (bvule n (bvsub cap used)) (bvule n (_ bv6 64)) (bvult j n)))
(check-sat)
(assert (not (and (bvult (bvsub n (_ bv1 64)) (_ bv16 64))
 (bvult (bvadd used j) cap)
 (distinct (bvsub used cap) (bvneg j))
 (= (= (bvadd n (bvneg (bvadd j (_ bv1 64)))) (_ bv0 64))
    (= (bvadd j (_ bv1 64)) n)))))
(check-sat)""",["sat","unsat"])


def check(client,z3):
    reply(client,z3)
    code=instructions(client,"11TextDecoder4push","T")
    composition(client,code,z3)
    program=byte_program(client,code)
    reference=Path(__file__).with_name("text_transition.c").read_text()
    with tempfile.TemporaryDirectory() as tmp:
        src=Path(tmp)/"transition.c"
        src.write_text(reference.replace("/* EMITTED BYTE STEP */",program))
        exe=Path(tmp)/"transition"
        subprocess.run(["cc","-std=c11","-O2","-Wall","-Werror=uninitialized",src,"-o",exe],check=True)
        subprocess.run([exe],check=True)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("z3",type=Path)
    args=cli.parse_args()
    check(args.client,args.z3)
