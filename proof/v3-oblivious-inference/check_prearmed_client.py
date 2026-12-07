"""Check the measured timer setup, expiration, protected cutoff and notification."""
import argparse
import hashlib
from pathlib import Path

from check_cache import instructions
from check_fixed_checkpoint_record import predicate
from check_notification_target import check_mask, check_timespec
from check_wipe import block
from compare_stack_wipe import relocations, rodata, symbols
from development_profiles import PREARMED_CLIENT


def check(client, z3):
    if hashlib.sha256(client.read_bytes()).hexdigest()!=PREARMED_CLIENT:
        raise ValueError("different prearmed client")
    names, got=symbols(client), relocations(client)
    for slot,suffix in ((0x9e2a90,"timerfd_create"),(0x9e2a98,"timerfd_settime"),
                        (0x9e28a8,"8Response4body"),(0x9e2978,"clock_gettime"),
                        (0x9e2800,"12UnixDatagram4send"),(0x9e28d0,"11OpenOptions5__open")):
        if not names[got[slot]].endswith(suffix):
            raise ValueError("different native checkpoint helper")
    if "18default_read_exact" not in names[0x5b5e60] or "12spawn_scoped" not in names[0x5bec20]:
        raise ValueError("different timer read or request thread")
    base, data=rodata(client)
    if data[0xae1e4-base:0xae1e4-base+12]!=b"/dev/urandom":
        raise ValueError("different timer entropy source")
    def code(pc):
        return instructions(client,names[pc],"t")
    draw=code(0x5b7950)
    block(draw,0x5b797a,"""lea -0x50979d(%rip),%rdx
lea 0x10(%rsp),%rdi
lea 0x20(%rsp),%rsi
mov $0xc,%ecx
call *0x42af3a(%rip)
cmpl $0x1,0x10(%rsp)
jne 5b79a4""")
    block(draw,0x5b79ac,"""lea 0xc(%rsp),%rdi
lea 0x8(%rsp),%rsi
mov $0x4,%edx
call 5b5e60
mov %rax,%r14
mov 0xc(%rsp),%edi
call *0x42ad9b(%rip)
mov %r14,%rdx
test %r14,%r14
jne 5b7a0b
mov 0x8(%rsp),%esi
mov %rbx,%rdi
call 5b7a20""")
    block(code(0x5b7a20),0x5b7a20,"""and $0x7ffffff,%esi
lea (%rsi,%rdi,1),%rdx
xor %eax,%eax
cmp %rdi,%rdx
setae %al
ret""")
    check_mask(z3)
    timer=code(0x5be760)
    block(timer,0x5be76b,"""mov %rsi,%rdi
call 5b7950
mov %rdx,%r14
cmp $0x1,%rax
je 5be845
mov $0x1,%edi
mov $0x80000,%esi
call *0x424300(%rip)
test %eax,%eax
js 5be81e
mov %eax,%ebp
mov %r14,%rax
shr $0x9,%rax
movabs $0x44b82fa09b5a53,%rcx
mul %rcx
shr $0xb,%rdx
imul $0x3b9aca00,%rdx,%rax
sub %rax,%r14
xorps %xmm0,%xmm0
movaps %xmm0,(%rsp)
mov %rdx,0x10(%rsp)
mov %r14,0x18(%rsp)
mov %rsp,%rdx
mov %ebp,%edi
mov $0x1,%esi
xor %ecx,%ecx
call *0x4242b9(%rip)
test %eax,%eax
je 5be858""")
    check_timespec(z3)
    block(code(0x5bddf0),0x5bde0a,"""lea 0x38(%rsp),%rdi
call 5be760
cmpl $0x1,0x38(%rsp)
jne 5bde50""")
    block(code(0x5bddf0),0x5bdeab,"""lea 0x38(%rsp),%rsi
mov %rbx,%rdi
call 5b5f90""")
    run=code(0x5b5f90)
    block(run,0x5b6065,"""call 5bec20
mov 0x18(%rsp),%rax
mov 0x20(%rsp),%r15
test %rax,%rax
je 5b6385
mov 0x28(%rsp),%rcx
mov %rax,0x18(%rsp)
mov %r15,0x20(%rsp)
mov %rcx,0x28(%rsp)
mov %rbp,%rdi
call 5be890
mov %rax,%r15
test %rax,%rax
jne 5b6127
mov $0x1,%ecx
xor %eax,%eax
lock cmpxchg %ecx,(%r12)""")
    block(code(0x5be890),0x5be890,"""push %rax
movq $0x0,(%rsp)
mov %rsp,%rsi
mov $0x8,%edx
call 5b5e60
test %rax,%rax
je 5be8ad
pop %rcx
ret
cmpq $0x1,(%rsp)
jne 5be8b8
xor %eax,%eax
pop %rcx
ret""")
    block(run,0x5b61c0,"""mov 0x80(%rsp),%r12
cmp $0xffffffffffffffff,%r12
setne 0x40(%rsp)
lea 0x40(%rsp),%rsi
mov $0x1,%edx
mov %r13,%rdi
call *0x42c61c(%rip)""")
    if names[got[0x9e2f18]] != "write":
        raise ValueError("different connected datagram write")
    block(instructions(client,names[got[0x9e2800]],"T"),0x8862f7,"""mov (%rdi),%edi
call *0x15cc19(%rip)
mov %rax,%rbx
mov %rax,%rdx
cmp $0xffffffffffffffff,%rax
jne 886332""")
    worker=code(0x5bb810)
    block(worker,0x5bb88c,"""cmpb $0x0,0x18(%rsp)
jne 5bbb65
mov %rsp,%rdi
call *0x427008(%rip)
cmp $0x10,%rdx
jne 5bbb65
mov %rax,%rdi
call 5bc090
test %al,%al
je 5bbb65
mov 0x8(%r14),%rbx
mov $0x1,%ecx
xor %eax,%eax
lock cmpxchg %ecx,(%rbx)""")
    predicate(code(0x5bc090),z3)
    block(worker,0x5bb93d,"""lea 0x40(%rsp),%rsi
mov $0x1,%edi
call *0x42702b(%rip)
test %eax,%eax
je 5bbab4""")
    block(worker,0x5bbab4,"""imul $0x3b9aca00,0x40(%rsp),%rax
add 0x48(%rsp),%rax
cmp %rax,(%r14)
jbe 5bbb46""")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("z3",type=Path)
    args=cli.parse_args()
    check(args.client,args.z3)
    print("verified timer enrollment, expiration read, protected eligibility and notification blocks")
