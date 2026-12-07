"""Bind ordinary service confirmation to all 36 bytes on its response stream."""
import argparse
import hashlib
import struct
from pathlib import Path

from check_cache import instructions
from check_client_reply import solve
from check_service_div import SERVICE
from check_wipe import block
from compare_stack_wipe import relocations, rodata, symbols


def error_tags(path,step,table):
    base,data = rodata(path)
    # For every possible tagged error, follow all ordinary control paths.
    # Classifiers and destructor calls can clobber RAX but every error path
    # overwrites the tag before returning. No error fabricates a byte count.
    targets = struct.unpack_from("<4i",data,table-base)
    pending = [(table+offset,None) for offset in targets]
    seen = set()
    returns = set()
    while pending:
        pc,tag = pending.pop()
        if (pc,tag) in seen: continue
        seen.add((pc,tag))
        nxt,asm = step[pc]
        op,_,arg = asm.partition(" ")
        if op == "ret":
            returns.add(tag)
            continue
        if op == "mov" and arg in ("$0x1,%eax","$0x2,%eax"):
            tag = int(arg.split(",")[0][1:],16)
        elif op == "call" or (op not in ("cmp","test") and
                              arg.split(",")[-1] in ("%eax","%rax","%ax","%al","%ah")):
            tag = None
        if op != "jmp": pending.append((nxt,tag))
        if op.startswith("j"): pending.append((int(arg,16),tag))
    if returns != {1,2}:
        raise ValueError("socket error can advance the receipt cursor")


def check(path,z3):
    if hashlib.sha256(path.read_bytes()).hexdigest() != SERVICE:
        raise ValueError("different service")
    names = symbols(path)
    def function(pc,fragment):
        if fragment not in names[pc]:
            raise ValueError("different receipt helper")
        return instructions(path,names[pc],"t")
    read = function(0x14e30,"7effects10read_frame")
    respond = function(0x12890,"9confirmed7respond")
    same = function(0x13820,"11same_digest")
    if not ("4read4Read4read" in names[0x1c8d0] and "VsockStream" in names[0x1c8d0] and
            names[0x20d30].endswith("8protocol7io_step") and "13send_response" in names[0x14af0] and
            "11write_frame" in names[0x14f50]):
        raise ValueError("different transport helper")
    slots = relocations(path)
    socket = instructions(path,names[0x1c8d0],"T")
    block(socket,0x1c8d0,"""sub $0x18,%rsp
mov %rdx,%rcx
mov %rsi,%rdx
mov (%rdi),%esi
lea 0x8(%rsp),%rdi
xor %r8d,%r8d
call *0x5ad3ee(%rip)
cmpl $0x1,0x8(%rsp)
jne 1c908
mov 0xc(%rsp),%edi
call *0x5acd5d(%rip)
mov %rax,%rdx
mov $0x1,%eax
add $0x18,%rsp
ret
mov 0x10(%rsp),%rdx
xor %eax,%eax
add $0x18,%rsp
ret""")
    if slots[0x5c9cd8] != 0x1ca20 or not names[0x1ca20].endswith("3sys6socket4recv"):
        raise ValueError("different socket receive")
    recv = instructions(path,names[0x1ca20],"T")
    block(recv,0x1ca20,"""push %rbx
mov %rdi,%rbx
mov %esi,%edi
mov %rdx,%rsi
mov %rcx,%rdx
mov %r8d,%ecx
call *0x5acbbb(%rip)
cmp $0xffffffffffffffff,%rax
je 1ca48
mov %rax,0x8(%rbx)
xor %eax,%eax
mov %eax,(%rbx)
mov %rbx,%rax
pop %rbx
ret
call *0x5ad222(%rip)
mov (%rax),%edi
call *0x5accf2(%rip)
mov %eax,0x4(%rbx)
mov $0x1,%eax
mov %eax,(%rbx)
mov %rbx,%rax
pop %rbx
ret""")
    if names[slots[0x5c95f0]] != "recv":
        raise ValueError("different libc receive")
    step = instructions(path,names[0x20d30],"T")
    block(step,0x20d30,"""mov %rsi,%rdx
cmp $0x1,%rdi
jne 20d63
push %r15
push %r14
push %rbx
sub $0x10,%rsp
mov %edx,%r14d
and $0x3,%r14d
lea 0x47fbbc(%rip),%rax
movslq (%rax,%r14,4),%rcx
add %rax,%rcx
jmp *%rcx""")
    block(step,0x20d63,"xor %eax,%eax\nret")
    error_tags(path,step,step[0x20d49][0]+0x47fbbc)
    # Preserve the same stream and retained response across the writer and
    # reader. Only a successful 32-byte payload reaches the digest comparison.
    block(respond,0x12890,"""push %r15
push %r14
push %rbx
sub $0x50,%rsp
mov %rsi,%r15
mov 0x78(%rsp),%rbx
mov 0x70(%rsp),%r14
mov %rbx,(%rsp)
mov %rdx,%rsi
mov %rcx,%rdx
mov %r8,%rcx
mov %r9,%r8
mov %r14,%r9
call 14af0
test %al,%al
je 12950
cmp $0x4,%rbx
jb 12960
add $0xfffffffffffffffc,%rbx
add $0x4,%r14
mov %r15,%rdi
mov %r14,%rsi
mov %rbx,%rdx
mov %rbx,%rcx
call 14f50
mov %eax,%ecx
mov $0x1,%al
cmp $0xff,%cl
jne 12956
xorps %xmm0,%xmm0
movaps %xmm0,0x20(%rsp)
movaps %xmm0,0x10(%rsp)
lea 0x30(%rsp),%rdi
lea 0x10(%rsp),%rdx
mov $0x20,%ecx
mov $0x20,%r8d
mov %r15,%rsi
call 14e30
cmpb $0x1,0x30(%rsp)
je 12954
cmpq $0x20,0x38(%rsp)
jne 12954
lea 0x30(%rsp),%r15
mov %r15,%rdi
mov %r14,%rsi
mov %rbx,%rdx
call *0x5b6b51(%rip)
lea 0x10(%rsp),%rdi
mov %r15,%rsi
call 13820
or $0x2,%al
jmp 12956
xor %eax,%eax
jmp 12956
mov $0x2,%al
add $0x50,%rsp
pop %rbx
pop %r14
pop %r15
ret""")
    digest = names[relocations(path)[respond[0x12939][0]+0x5b6b51]]
    if not digest.endswith("7effects4Hash6sha256") or "11ReceiptHash" not in digest:
        raise ValueError("different received digest contract")
    block(same,0x13820,"""movdqu (%rdi),%xmm0
movdqu 0x10(%rdi),%xmm1
movdqu (%rsi),%xmm2
pcmpeqb %xmm0,%xmm2
movdqu 0x10(%rsi),%xmm0
pcmpeqb %xmm1,%xmm0
pand %xmm2,%xmm0
pmovmskb %xmm0,%eax
cmp $0xffff,%eax
sete %al
ret""")
    # Both loops keep their cursor and stream pointer in callee-saved
    # registers. The checked IO contract bounds a positive return by demand.
    block(read,0x14e30,"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x18,%rsp
mov %r8,0x10(%rsp)
mov %rcx,(%rsp)
mov %rdx,%r14
mov %rdi,%rbx
movl $0x0,0xc(%rsp)
mov (%rsi),%r15
xor %r13d,%r13d
lea 0x7a6e(%rip),%rbp
lea 0xbec7(%rip),%r12
jmp 14e80
nopl 0x0(%rax,%rax,1)
cmp $0x1,%rax
jne 14f21
cmp $0x4,%r13
jae 14eb1
mov $0x4,%edx
sub %r13,%rdx
lea (%rsp,%r13,1),%rsi
add $0xc,%rsi
mov %r15,%rdi
call *%rbp
mov %rax,%rdi
mov %rdx,%rsi
call *%r12
test %rax,%rax
jne 14e70
test %rdx,%rdx
je 14f21
add %rdx,%r13
cmp $0x4,%r13
jb 14e80
mov 0xc(%rsp),%ecx
mov %ecx,%r13d
bswap %r13d
mov $0x4,%al
cmp %r13,(%rsp)
jb 14f23
test %ecx,%ecx
je 14f23
cmp %r13,0x10(%rsp)
jb 14f23
mov %rbx,(%rsp)
xor %ebx,%ebx
jmp 14eeb
cs nopw 0x0(%rax,%rax,1)
cmp $0x1,%rax
jne 14f3c
cmp %r13,%rbx
jae 14f15
mov %r13,%rdx
sub %rbx,%rdx
lea (%r14,%rbx,1),%rsi
mov %r15,%rdi
call *%rbp
mov %rax,%rdi
mov %rdx,%rsi
call *%r12
test %rax,%rax
jne 14ee0
test %rdx,%rdx
je 14f3c
add %rdx,%rbx
cmp %r13,%rbx
jb 14eeb
mov (%rsp),%rbx
mov %r13,0x8(%rbx)
xor %eax,%eax
jmp 14f28
mov $0x3,%al
mov %al,0x1(%rbx)
mov $0x1,%al
mov %al,(%rbx)
mov %rbx,%rax
add $0x18,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret
mov $0x3,%al
mov (%rsp),%rbx
jmp 14f23""")
    # With 1..32 bytes left, the native 64-bit update cannot wrap or
    # finish early. A stop/EOF leaves every strict prefix unconfirmed.
    solve(z3,"""(set-logic QF_BV)
(declare-const size (_ BitVec 64))(declare-const cursor (_ BitVec 64))
(declare-const n (_ BitVec 64))(declare-const forwarded (_ BitVec 64))
(assert (and (bvule size (_ bv32 64)) (bvult cursor size)
             (bvugt n (_ bv0 64)) (bvule n (bvsub size cursor))))
(define-fun next () (_ BitVec 64) (bvadd cursor n))
(check-sat)
(push)(assert (not (and (bvult cursor next) (bvule next size)
 (= (not (bvult next size)) (= next size)))))(check-sat)(pop)
(assert (and (= size (_ bv32 64)) (= next size)
             (bvule (bvadd (_ bv4 64) next) forwarded) (bvult forwarded (_ bv36 64))))
(check-sat)""",["sat","unsat","unsat"])
    return digest


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    cli.add_argument("z3",type=Path)
    args=cli.parse_args()
    print("confirmation requires the entire addressed receipt, with comparison against",check(args.service,args.z3))
